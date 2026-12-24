module

public import TFIMCKG.NewResults.Blocks.Filtration
public import TFIMCKG.NewResults.Rods.Characterization
public import TFIMCKG.OrderedFreeMarkedCylinderMesh

/-!
# Bounded tests under the spatial tilt

Appendix K.4.2, L5666–5674. Tests may vary with the grid. Convergence
under the bare bridge suffices, since for each fixed square the entire
spatial action is bounded independently of the number of time slots.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-- Mean on all space-time bits with the physical periodic time bonds. -/
def rodGridMean (L : ℕ) (b : Boundary) (K g : ℝ) (M : ℕ) :
    (SpinConfig (GraphFKVertex (Site L) M) → ℝ) → ℝ :=
  disorderedIsingMean (graphFKSrc (spinSpatialSrc (L := L) (b := b)))
    (graphFKDst spinSpatialDst) (graphFKCoupling M (fun _ => K) g) (fun _ => 0)

variable {L : ℕ} (b : Boundary) (K : ℝ) {g : ℝ}

theorem rodGridMean_tendsto (hL : 0 < L) (hg : 0 < g)
    (F : (n : ℕ) → SpinConfig (GraphFKVertex (Site L) (rodGridIndex n)) → ℝ)
    {f : OrderedUnitRodArray (Site L) → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n a, |F n a| ≤ B)
    (ht : ∀ᵐ w ∂orderedUniformPoissonWorldline (Site L) ⟨g,hg.le⟩,
      Tendsto (fun n => F n (orderedWorldlineRead orderedPoissonWorldlinePath
        (rodGridIndex n) w)) atTop (𝓝 (f (orderedWorldlineRealRead
          (orderedPoissonWorldlinePath w))))) :
    Tendsto (fun n => rodGridMean L b K g (rodGridIndex n) (F n)) atTop
      (𝓝 (∫ ω, f ω ∂rodMeasure L b K ⟨g,hg.le⟩)) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let r : ℝ≥0 := ⟨g,hg.le⟩
  let ν := orderedUniformPoissonWorldline (Site L) r
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum (Site L)) r (orderedUniformPoissonRate_tag (Site L) r)
  let s := spinSpatialSrc (L := L) (b := b)
  let d := spinSpatialDst (L := L) (b := b)
  let c : Empty → Site L := Empty.elim
  let ext : Empty → ℝ → Bool := Empty.elim
  let R := orderedWorldlineRealRead ∘ orderedPoissonWorldlinePath (V := Site L)
  let T := orderedWorldlineRead (orderedPoissonWorldlinePath (V := Site L))
  let E (n : ℕ) := orderedWorldlineSignedMeshEnergy (rodGridIndex n) s d c K ext ∘
    T (rodGridIndex n)
  obtain ⟨H⟩ := orderedPoissonPhysicalSignedRiemann ν s d c K ext (fun i => i.elim)
  have hi : (∫ ω, f ω ∂rodMeasure L b K r) =
      orderedWorldlineTiltMean ν (rodAction L b K) (f ∘ R) := by
    unfold rodMeasure
    rw [integral_map rodRead_measurable.aemeasurable hf.aestronglyMeasurable]
    exact orderedNormalizedGibbs_integral_eq_tiltMean ν _ (f ∘ R) H.measEnergy _
      (fun w => orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath w) ext)
  rw [hi]
  have hl := orderedWorldlineTiltMean_tendsto ν E (fun n => F n ∘ T (rodGridIndex n))
    (rodAction L b K) (f ∘ R) H.C B hB (fun n => H.measMesh _)
    (fun n => (measurable_of_countable (F n)).comp (orderedPoissonWorldlineRead_measurable _))
    H.measEnergy (hf.comp rodRead_measurable) (fun n => H.boundMesh _)
    (fun n => ae_of_all _ fun w => hb n _) H.boundEnergy
    (H.limitEnergy.mono fun w hw => hw.comp tendsto_rodGridIndex) ht
  have hu := orderedWorldlineUnweightedMeshRegistration_actualPoisson s d
    (orderedUniformPoissonRate (Site L) r) (orderedUniformPoissonTag (Site L))
    (orderedUniformPoissonTag_sum (Site L)) r (orderedUniformPoissonRate_tag (Site L) r) hg
  apply hl.congr
  intro n
  have he := orderedWorldlineSignedMeshRegistration_of_unweighted ν orderedPoissonWorldlinePath
    s d c K g ext hu (rodGridIndex n) (F n)
  have hz (M : ℕ) : orderedSignedWorldlineMeshField M K c
      (fun i j => ext i (orderedWorldlineStepTime M j)) = 0 := by
    funext z
    simp [orderedSignedWorldlineMeshField]
  unfold orderedSignedWorldlineMeshMean at he
  rw [hz] at he
  exact he.symm

/-- The test at x may use every time slot of every rod other than x. -/
def RodGridInequality (L : ℕ) (b : Boundary) (K g γ : ℝ) (M : ℕ) : Prop :=
  let A := rodGridMean L b K g M
  ∀ (f : SpinConfig (GraphFKVertex (Site L) M) → ℝ)
    (p : Site L → SpinConfig (GraphFKVertex (Site L) M) → ℝ),
    (∀ x a a', (∀ y, y ≠ x → ∀ t, a (y,t) = a' (y,t)) → p x a = p x a') →
    γ * (A (fun a => f a ^ 2) - (A f)^2) ≤
      ∑ x, A (fun a => (f a - p x a)^2)

/-- Conditional means can be taken bounded everywhere, preserving
measurability in the exterior sigma algebra. -/
theorem exists_rodBoundedPredictor (μ : Measure (OrderedUnitRodArray (Site L)))
    [IsProbabilityMeasure μ] {f : OrderedUnitRodArray (Site L) → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ w, |f w| ≤ B) (x : Site L) :
    ∃ p : OrderedUnitRodArray (Site L) → ℝ, Measurable[rodExterior x] p ∧
      (∀ w, |p w| ≤ B) ∧ p =ᵐ[μ] μ[f | rodExterior x] := by
  let q := μ[f | rodExterior x]
  have hm : Measurable[rodExterior x] q := stronglyMeasurable_condExp.measurable
  refine ⟨fun w => max (-B) (min B (q w)), measurable_const.max (measurable_const.min hm),
    fun w => abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  have hu : ∀ᵐ w ∂μ, q w ≤ B :=
    condExp_le_nonneg_const hB (ae_of_all _ fun w => (abs_le.mp (hb w)).2)
  have hl : ∀ᵐ w ∂μ, μ[-f | rodExterior x] w ≤ B :=
    condExp_le_nonneg_const hB (ae_of_all _ fun w => neg_le.mpr (abs_le.mp (hb w)).1)
  filter_upwards [hu,hl,condExp_neg (μ := μ) f (rodExterior x)] with w hh h he
  rw [he] at h
  rw [min_eq_right hh, max_eq_right (neg_le.mp h)]

/-- Approximate a predictor with exactly the same exclusion constraint
on each grid. The marked sample here has the untilted probability law. -/
theorem exists_rodGridPredictor (hL : 0 < L) (x : Site L)
    (ν : Measure (OrderedPoissonWorldlineSample (Site L))) [IsProbabilityMeasure ν]
    {p : OrderedUnitRodArray (Site L) → ℝ}
    (hp : Measurable[rodExterior x] p) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ w, |p w| ≤ B) :
    ∃ P : (n : ℕ) → SpinConfig (GraphFKVertex (Site L) (rodGridIndex n)) → ℝ,
      (∀ n a a', (∀ y, y ≠ x → ∀ t, a (y,t) = a' (y,t)) → P n a = P n a') ∧
      (∀ n a, |P n a| ≤ B) ∧ ∀ᵐ w ∂ν, Tendsto (fun n =>
        P n (orderedWorldlineRead orderedPoissonWorldlinePath (rodGridIndex n) w)) atTop
          (𝓝 (p (orderedWorldlineRealRead (orderedPoissonWorldlinePath w)))) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let R := orderedWorldlineRealRead ∘ orderedPoissonWorldlinePath (V := Site L)
  let S (w : OrderedPoissonWorldlineSample (Site L)) (y : {y : Site L // y ≠ x}) :=
    orderedPoissonWorldlinePath w y.val
  have hm : Measurable[orderedWorldlineRealSigma S] (p ∘ R) := by
    apply hp.comp
    rintro s ⟨t,ht,rfl⟩
    exact ⟨t,ht,rfl⟩
  obtain ⟨G,hG,ht⟩ := exists_rodGridApprox S
    (fun i t => orderedPoissonWorldlinePath_measurable i.val t)
    (fun w i => orderedPoissonWorldline_leftRegular w i.val) ν hm hB (fun w => hb _)
  refine ⟨fun n a => G n fun z => a (z.1.val,z.2), ?_, fun n a => hG n _, ht⟩
  intro n a a' ha
  exact congrArg (G n) (funext fun z => ha _ z.1.property _)

/-- A lower bound that holds on arbitrarily fine factorial meshes of
this fixed square gives the same rate in the continuum. The threshold for
mesh refinement may depend on the volume. -/
theorem le_rodHeatBathGap_of_grid (hL : 0 < L) (hg : 0 < g) {γ : ℝ}
    (hh : ∃ᶠ n in atTop, RodGridInequality L b K g γ (rodGridIndex n)) :
    γ ≤ rodHeatBathGap L b K g hL hg := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let r : ℝ≥0 := ⟨g,hg.le⟩
  let ν := orderedUniformPoissonWorldline (Site L) r
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum (Site L)) r (orderedUniformPoissonRate_tag (Site L) r)
  let μ := rodMeasure L b K r
  let _ : IsProbabilityMeasure μ := rodMeasure_isProbability b K r hL
  apply (rodHeatBathGap_characterization L b K g hL hg).2.2.2.2.2
  rintro f hf ⟨B,hb⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb fun _ => false)
  have hi : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun w => by simpa using hb w)
  let R := orderedWorldlineRealRead ∘ orderedPoissonWorldlinePath (V := Site L)
  have hm : Measurable[orderedWorldlineRealSigma orderedPoissonWorldlinePath] (f ∘ R) :=
    hf.comp (Measurable.of_comap_le le_rfl)
  obtain ⟨F,hF,ht⟩ := exists_rodGridApprox orderedPoissonWorldlinePath
    orderedPoissonWorldlinePath_measurable orderedPoissonWorldline_leftRegular ν hm hB
    (fun w => hb _)
  choose p hp hpb hpe using exists_rodBoundedPredictor μ hB hb
  choose P hP hPb hPt using fun x => exists_rodGridPredictor hL x ν (hp x) hB (hpb x)
  have h₁ := rodGridMean_tendsto b K hL hg F hf hB hF ht
  have h₂ := rodGridMean_tendsto b K hL hg (fun n a => F n a ^ 2) (hf.pow_const 2)
    (sq_nonneg B) (fun n a => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hF n a) 2) (ht.mono fun _ hw => hw.pow 2)
  have h₃ (x : Site L) := rodGridMean_tendsto b K hL hg
    (fun n a => (F n a - P x n a)^2)
    ((hf.sub ((hp x).mono (rodExterior_le x) le_rfl)).pow_const 2)
    (sq_nonneg (B+B)) (fun n a => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hF n a) (hPb x n a))) 2)
    (by filter_upwards [ht,hPt x] with w h₁ h₂ using (h₁.sub h₂).pow 2)
  change γ * variance f μ ≤ rodDirichlet μ f
  rw [variance_eq_sub hi, rodDirichlet_eq_sum]
  have he : (∑ x, ∫ w, (f w - p x w)^2 ∂μ) =
      ∑ x, ∫ w, (f w - μ[f | rodExterior x] w)^2 ∂μ := by
    refine Finset.sum_congr rfl fun x _ => integral_congr_ae ?_
    filter_upwards [hpe x] with w hw
    rw [hw]
  rw [← he]
  exact le_of_tendsto_of_tendsto_of_frequently ((h₂.sub (h₁.pow 2)).const_mul γ)
    (tendsto_finsetSum Finset.univ fun x _ => h₃ x) (hh.mono fun n hn =>
      hn (F n) (fun x => P x n) fun x => hP x n)

end TFIMCKG
