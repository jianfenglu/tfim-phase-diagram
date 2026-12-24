module
public import TFIMCKG.OrderedFKAmbientFreeESLimit
public import TFIMCKG.OrderedFKAmbientRationalRod
public import TFIMCKG.OrderedFKAmbientAxialFromPercolation
public import Mathlib.MeasureTheory.Measure.Sum

/-! A common measurable full-support set for the native free law and
all finite free laws. Outside that null set use same-rod fallback
geometry, making literal unbounded flags measurable without changing
any finite/limiting probabilities or completing a different carrier. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical Topology

theorem orderedFKAmbientCommonSimpleCarrier_exists
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : Measure OrderedFKAmbientDyadicCode)
    (hSupp : ∀ᵐ C ∂μ,OrderedFKAmbientSimpleDecoded C) :
    ∃ G : Set OrderedFKAmbientDyadicCode, MeasurableSet G ∧
      (∀ C∈G,OrderedFKAmbientSimpleDecoded C) ∧
      (∀ᵐ C ∂μ,C∈G) ∧
      ∀ R,∀ᵐ C ∂orderedFKAmbientFreeDyadicLaw R K hK g hg,C∈G := by
  let η : Option ℕ→Measure OrderedFKAmbientDyadicCode
    | none => μ
    | some R => orderedFKAmbientFreeDyadicLaw R K hK g hg
  let ν := Measure.sum η
  have hη : ∀ᵐ C ∂ν,OrderedFKAmbientSimpleDecoded C := by
    apply Measure.ae_sum_iff.mpr
    intro i
    cases i with
    | none => exact hSupp
    | some R => exact orderedFKAmbientFiniteSimpleDecoded_ae R K g hK hg
  let B : Set OrderedFKAmbientDyadicCode := {C | ¬OrderedFKAmbientSimpleDecoded C}
  have hz : ν B=0 := by
    exact ae_iff.mp hη
  let G := (toMeasurable ν B)ᶜ
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hgG : ∀ C∈G,OrderedFKAmbientSimpleDecoded C := by
    intro C hC
    by_contra he
    exact hC (subset_toMeasurable ν B he)
  have he : ∀ᵐ C ∂ν,C∈G := compl_mem_ae_iff.mpr ((measure_toMeasurable (μ:=ν) B).trans hz)
  have hw := Measure.ae_sum_iff.mp he
  exact ⟨G,hG,hgG,hw none,fun R=>hw (some R)⟩

def orderedFKAmbientRegularizedInside
    (G : Set OrderedFKAmbientDyadicCode) (R : ℕ) (p q : OrderedContinuumFKPoint) :
    Set OrderedFKAmbientDyadicCode :=
  {C | if C∈G then C∈orderedFKAmbientInsideConnection R p q else p.1=q.1}

theorem orderedFKAmbientRegularizedInside_measurable
    (G : Set OrderedFKAmbientDyadicCode) (hG : MeasurableSet G)
    (R : ℕ) (p q : OrderedContinuumFKPoint) :
    MeasurableSet (orderedFKAmbientRegularizedInside G R p q) := by
  by_cases h : p.1=q.1
  · have he : orderedFKAmbientRegularizedInside G R p q =
        (G∩orderedFKAmbientInsideConnection R p q)∪Gᶜ := by
      ext C
      by_cases hC : C∈G <;> simp [orderedFKAmbientRegularizedInside,hC,h]
    rw [he]
    exact (hG.inter (orderedFKAmbientInsideConnection_measurable R p q)).union hG.compl
  · have he : orderedFKAmbientRegularizedInside G R p q =
        G∩orderedFKAmbientInsideConnection R p q := by
      ext C
      by_cases hC : C∈G <;> simp [orderedFKAmbientRegularizedInside,hC,h]
    rw [he]
    exact hG.inter (orderedFKAmbientInsideConnection_measurable R p q)

theorem orderedFKAmbientRegularizedInside_mono
    (G : Set OrderedFKAmbientDyadicCode) (p q : OrderedContinuumFKPoint) :
    Monotone (fun R=>orderedFKAmbientRegularizedInside G R p q) := by
  intro R U h C hC
  change (if C∈G then C∈orderedFKAmbientInsideConnection U p q else p.1=q.1)
  change (if C∈G then C∈orderedFKAmbientInsideConnection R p q else p.1=q.1) at hC
  by_cases hG : C∈G
  · rw [if_pos hG] at hC ⊢
    exact orderedFKAmbientInsideConnection_mono_window p q h hC
  · rwa [if_neg hG] at hC ⊢

theorem orderedFKAmbientRegularizedReached_good
    (G : Set OrderedFKAmbientDyadicCode) {C : OrderedFKAmbientDyadicCode} (hC : C∈G)
    (p q : OrderedContinuumFKPoint) :
    C∈orderedContinuumFKReached (orderedFKAmbientRegularizedInside G) p q ↔
      C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q := by
  simp only [orderedContinuumFKReached,Set.mem_iUnion,orderedFKAmbientRegularizedInside,
    Set.mem_setOf_eq,if_pos hC]

theorem orderedFKAmbientRegularizedReached_bad
    (G : Set OrderedFKAmbientDyadicCode) {C : OrderedFKAmbientDyadicCode} (hC : C∉G)
    (p q : OrderedContinuumFKPoint) :
    C∈orderedContinuumFKReached (orderedFKAmbientRegularizedInside G) p q ↔ p.1=q.1 := by
  simp only [orderedContinuumFKReached,Set.mem_iUnion,orderedFKAmbientRegularizedInside,
    Set.mem_setOf_eq,if_neg hC]
  exact ⟨fun ⟨_,h⟩=>h,fun h=>⟨0,h⟩⟩

theorem orderedFKAmbientRegularizedUnbounded_good
    (G : Set OrderedFKAmbientDyadicCode) {C : OrderedFKAmbientDyadicCode} (hC : C∈G)
    (p : OrderedContinuumFKPoint) :
    C∈orderedContinuumFKUnbounded (orderedFKAmbientRegularizedInside G) p ↔
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p := by
  simp only [orderedContinuumFKUnbounded,Set.mem_setOf_eq,
    orderedFKAmbientRegularizedReached_good G hC]

theorem orderedFKAmbientRegularizedGeometry
    (G : Set OrderedFKAmbientDyadicCode) (hG : ∀ C∈G,OrderedFKAmbientSimpleDecoded C)
    (C : OrderedFKAmbientDyadicCode) :
    OrderedFKReachedEquivalence (orderedFKAmbientRegularizedInside G) C ∧
      OrderedFKSameSiteRational (orderedFKAmbientRegularizedInside G) C := by
  by_cases hc : C∈G
  · have he := orderedFKAmbientReached_equivalence C
    have hs := orderedFKAmbientSameSiteRational_of_simpleDecoded C (hG C hc)
    have hh := orderedFKAmbientRegularizedReached_good G hc
    refine ⟨⟨fun p=>(hh p p).mpr (he.refl p),
      fun {p q} h=>(hh q p).mpr (he.symm ((hh p q).mp h)),
      fun {p q z} hp hq=>(hh p z).mpr (he.trans ((hh p q).mp hp) ((hh q z).mp hq))⟩,?_⟩
    intro p
    obtain ⟨q,hq⟩ := hs p
    exact ⟨q,(hh _ _).mpr hq⟩
  · have hh := orderedFKAmbientRegularizedReached_bad G hc
    refine ⟨⟨fun p=>(hh p p).mpr rfl,fun {p q} h=>(hh q p).mpr ((hh p q).mp h).symm,
      fun {p q z} hp hq=>(hh p z).mpr (((hh p q).mp hp).trans ((hh q z).mp hq))⟩,?_⟩
    intro p
    exact ⟨orderedWorldlineZeroRational,(hh _ _).mpr rfl⟩

theorem orderedFKAmbientRegularizedInside_ae
    {G : Set OrderedFKAmbientDyadicCode} {μ : Measure OrderedFKAmbientDyadicCode}
    (hG : ∀ᵐ C ∂μ,C∈G) (R : ℕ) (p q : OrderedContinuumFKPoint) :
    orderedFKAmbientRegularizedInside G R p q=ᵐ[μ]orderedFKAmbientInsideConnection R p q := by
  filter_upwards [hG] with C hC
  change (if C∈G then C∈orderedFKAmbientInsideConnection R p q else p.1=q.1)=_
  rw [if_pos hC]

def orderedFKAmbientRegularizeAxialFK
    (v g a : ℝ) (hv : 0≤v) (hg : 0<g)
    (μ : Measure OrderedFKAmbientDyadicCode)
    (F : OrderedInfiniteFreeAxialFK v g hv hg μ a)
    (hF : F.inside=orderedFKAmbientInsideConnection)
    (G : Set OrderedFKAmbientDyadicCode) (hm : ∀ᵐ C ∂μ,C∈G)
    (hf : ∀ r N,∀ᵐ C ∂F.finite r N,C∈G) :
    OrderedInfiniteFreeAxialFK v g hv hg μ a := by
  have hU (p : OrderedContinuumFKPoint) :
      orderedContinuumFKUnbounded (orderedFKAmbientRegularizedInside G) p=ᵐ[μ]
        orderedContinuumFKUnbounded F.inside p := by
    rw [hF]
    filter_upwards [hm] with C hC
    exact propext (orderedFKAmbientRegularizedUnbounded_good G hC p)
  have hInt (p q : OrderedContinuumFKPoint) :
      (orderedContinuumFKUnbounded (orderedFKAmbientRegularizedInside G) p∩
        orderedContinuumFKUnbounded (orderedFKAmbientRegularizedInside G) q)=ᵐ[μ]
      (orderedContinuumFKUnbounded F.inside p∩orderedContinuumFKUnbounded F.inside q) := by
    filter_upwards [hU p,hU q] with C hp hq
    exact propext (and_congr (Iff.of_eq hp) (Iff.of_eq hq))
  have hi (ν : Measure OrderedFKAmbientDyadicCode) (hn : ∀ᵐ C ∂ν,C∈G)
      (r : ℕ) (p q : OrderedContinuumFKPoint) :
      ν.real (orderedFKAmbientRegularizedInside G r p q)=ν.real (F.inside r p q) := by
    rw [hF]
    exact measureReal_congr (orderedFKAmbientRegularizedInside_ae hn r p q)
  exact {
    inside := orderedFKAmbientRegularizedInside G
    inside_mono := orderedFKAmbientRegularizedInside_mono G
    finite := F.finite
    finite_probability := F.finite_probability
    finite_seam := fun r N=>(hi _ (hf r N) _ _ _).trans (F.finite_seam r N)
    local_approx := by
      intro r R
      simp_rw [hi μ hm R,fun N=>hi (F.finite r N) (hf r N) R]
      exact F.local_approx r R
    percolation_density := by rw [measureReal_congr (hU _)]; exact F.percolation_density
    percolation_translation := by intro r; rw [measureReal_congr (hU _),measureReal_congr (hU _)]; exact F.percolation_translation r
    uniqueness := by
      have h := F.uniqueness
      rw [hF] at h
      filter_upwards [hm,h] with C hC hu p q hp hq
      exact (orderedFKAmbientRegularizedReached_good G hC p q).mpr
        (hu p q ((orderedFKAmbientRegularizedUnbounded_good G hC p).mp hp)
          ((orderedFKAmbientRegularizedUnbounded_good G hC q).mp hq))
    fkg_unbounded := by
      intro p q
      rw [measureReal_congr (hU p),measureReal_congr (hU q),measureReal_congr (hInt p q)]
      exact F.fkg_unbounded p q
    }

end TFIMCKG
