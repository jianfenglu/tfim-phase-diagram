module
public import TFIMCKG.OrderedRationalFlipVariation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Uniform expectation of finite maxima pays variation all the way through
a proposed ordinary rational-cylinder limit. This is not a reconstruction
of endpoint values, a circular trace law or a proof of existence of a limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set Function
open scoped Classical NNReal ENNReal Topology

instance : Countable OrderedRationalFlipFamily := by
  let i : OrderedRationalFlipFamily →
      Σ n : ℕ,(Fin n→OrderedWorldlineRationalTime)×(Fin n→OrderedWorldlineRationalTime) :=
    fun F=>⟨F.n,F.left,F.right⟩
  let _ : Countable OrderedWorldlineRationalTime := Function.Injective.countable
    (f:=fun q : OrderedWorldlineRationalTime => (q.val:ℚ))
    (fun _ _ h=>Subtype.ext (Subtype.ext h))
  apply Function.Injective.countable (f:=i)
  rintro ⟨n,u,v,h₁,h₂⟩ ⟨m,a,b,k₁,k₂⟩ h
  change (⟨n,u,v⟩ : Σ n : ℕ,(Fin n→OrderedWorldlineRationalTime)×(Fin n→OrderedWorldlineRationalTime)) =
    ⟨m,a,b⟩ at h
  rcases Sigma.mk.inj_iff.mp h with ⟨rfl,h⟩
  have hh : (u,v)=(a,b) := eq_of_heq h
  have hu : u=a := congrArg Prod.fst hh
  have hv : v=b := congrArg Prod.snd hh
  subst a
  subst b
  rfl

instance : Nonempty OrderedRationalFlipFamily :=
  ⟨⟨0,Fin.elim0,Fin.elim0,(by intro i; exact Fin.elim0 i),
    (by intro i j _; exact Fin.elim0 i)⟩⟩

/-- One configuration has bounded rational variation if all finite,
disjoint half-open rational interval tests have a common finite flip bound.
In particular this bounds the variation of every sorted rational mesh. -/
def orderedRationalVariationBounded (w : OrderedSingleRationalRod) : Prop :=
  ∃ B : ℕ,∀ F : OrderedRationalFlipFamily,orderedRationalFlipCount F w≤B

theorem orderedLimit_rationalVariation_ae (z : ℤ×ℤ) (wall : OrderedBoxWall)
    (pad : Bool) (g : ℝ≥0) (K : ℝ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    ∀ᵐ X ∂μ, orderedRationalVariationBounded (orderedGlobalRationalRod z X) := by
  obtain ⟨e,he⟩ := exists_surjective_nat OrderedRationalFlipFamily
  let A (m : ℕ) := (Finset.range (m+1)).image e
  let f (m : ℕ) (X : OrderedGlobalRationalPath) :=
    orderedRationalFlipMax (A m) (orderedGlobalRationalRod z X)
  let G (m : ℕ) (X : OrderedGlobalRationalPath) : ℝ≥0∞ := (f m X:ℝ≥0∞)
  let H (X : OrderedGlobalRationalPath) := ⨆ m,G m X
  have hR (m : ℕ) : Measurable (fun X=>(f m X:ℝ)) :=
    orderedFiniteRationalObservable_measurable (orderedRationalFlipMax_finite (fun t=>(z,t)) (A m))
  have hMeas (m : ℕ) : Measurable (G m) := by
    simpa only [G,ENNReal.ofReal_natCast] using (hR m).ennreal_ofReal
  have hMono : Monotone G := by
    intro m n hmn X
    apply Nat.cast_le.mpr
    apply Finset.sup_mono
    exact Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hmn))
  have hI (m : ℕ) : Integrable (fun X=>(f m X:ℝ)) μ := by
    refine (integrable_const (↑((A m).sup OrderedRationalFlipFamily.n):ℝ)).mono'
      (hR m).aestronglyMeasurable (ae_of_all _ fun X=>?_ )
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast orderedRationalFlipMax_le_size (A m) (orderedGlobalRationalRod z X)
  have hFin (m : ℕ) :
      (∫⁻ X,G m X ∂μ)≤ENNReal.ofReal (Real.exp (8*|K|+2*(g:ℝ))) := by
    have hh := orderedLimitRationalFlipMax_expectation z wall pad g K (A m) μ hConv
    have heq := ofReal_integral_eq_lintegral_ofReal (hI m)
      (ae_of_all μ fun X=>Nat.cast_nonneg (f m X))
    simp only [ENNReal.ofReal_natCast] at heq
    rw [←heq]
    exact ENNReal.ofReal_le_ofReal hh
  have hH : (∫⁻ X,H X ∂μ)≤ENNReal.ofReal (Real.exp (8*|K|+2*(g:ℝ))) := by
    unfold H
    rw [lintegral_iSup hMeas hMono]
    exact iSup_le hFin
  have hHMeas : Measurable H := Measurable.iSup hMeas
  filter_upwards [ae_lt_top hHMeas (ne_of_lt (hH.trans_lt ENNReal.ofReal_lt_top))] with X hX
  let B := ⌈(H X).toReal⌉₊
  have hB : H X≤(B:ℝ≥0∞) := by
    calc
      _ = ENNReal.ofReal (H X).toReal := (ENNReal.ofReal_toReal hX.ne).symm
      _ ≤ ENNReal.ofReal (B:ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
      _ = _ := ENNReal.ofReal_natCast _
  refine ⟨B,?_⟩
  intro F
  obtain ⟨m,rfl⟩ := he F
  have hMem : e m∈A m := Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr (by omega),rfl⟩
  have hsmall : orderedRationalFlipCount (e m) (orderedGlobalRationalRod z X)≤f m X :=
    Finset.le_sup (f:=fun F=>orderedRationalFlipCount F (orderedGlobalRationalRod z X)) hMem
  have hTop : (f m X:ℝ≥0∞)≤H X := le_iSup (fun n=>G n X) m
  exact hsmall.trans (by exact_mod_cast (hTop.trans hB))

theorem orderedLimit_allSites_rationalVariation_ae (wall : OrderedBoxWall)
    (pad : Bool) (g : ℝ≥0) (K : ℝ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    ∀ᵐ X ∂μ,∀ z : ℤ×ℤ,orderedRationalVariationBounded (orderedGlobalRationalRod z X) :=
  ae_all_iff.mpr (fun z=>orderedLimit_rationalVariation_ae z wall pad g K μ hConv)

end TFIMCKG
