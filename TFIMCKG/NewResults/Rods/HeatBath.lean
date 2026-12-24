module

public import TFIMCKG.CriticalQuantumShell
public import TFIMCKG.OrderedWorldlineExteriorSigma
public import TFIMCKG.OrderedAmbientPaddedPhysicalSupport
public import TFIMCKG.OrderedPhysicalSpinFlipCovariance
public import Mathlib.Probability.CondVar
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# The continuum rod measure and the rate-one heat bath

The rod law of §6.3 (pp. 38–39, L1789) is a pushforward. Its sample
space records only the signs on the unit time interval. In particular,
neither the tests nor the conditioning sigma algebras see the Poisson
mark labels. The legacy bridge uses strict prefix counts and closes at
each site, so time 1 repeats time 0 almost surely.
-/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory ProbabilityTheory
open scoped NNReal

section Law

/-- The zero-field spatial action in the exponent of the tilt.
The edge type enumerates the geometric bonds once. An empty collar
removes all exterior terms, also on the periodic square. -/
def rodAction (L : ℕ) (b : Boundary) (K : ℝ)
    (w : OrderedPoissonWorldlineSample (Site L)) : ℝ :=
  orderedWorldlineSignedEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
    (Empty.elim : Empty → Site L) K (orderedPoissonWorldlinePath w) Empty.elim

/-- The measure on the marked sample before forgetting the mark labels.
The reference uses uniform signs, a Poisson process of rate `L² g`
with uniform site tags and conditioning on even counts at every site.
The density is `exp (rodAction …)` divided by its integral. -/
def rodMarkedMeasure (L : ℕ) (b : Boundary) (K : ℝ) (g : ℝ≥0) :
    Measure (OrderedPoissonWorldlineSample (Site L)) :=
  orderedNormalizedGibbsWeight (orderedUniformPoissonWorldline (Site L) g) (rodAction L b K)

/-- Physical law on all real-time spin readings, with the product
sigma algebra. The legacy real readout includes both endpoints. -/
def rodMeasure (L : ℕ) (b : Boundary) (K : ℝ) (g : ℝ≥0) :
    Measure (OrderedUnitRodArray (Site L)) :=
  (rodMarkedMeasure L b K g).map (orderedWorldlineRealRead ∘ orderedPoissonWorldlinePath)

variable {L : ℕ} (b : Boundary) (K : ℝ) (g : ℝ≥0)

/-- The tilt depends only on the physical readings, even pointwise on
the entire marked sample. The rational version equals the continuum
integral by the finite-jump theorem. -/
theorem rodAction_eq_read (hL : 0 < L) :
    rodAction L b K =
      orderedRationalWorldlineEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
        (Empty.elim : Empty → Site L) K Empty.elim ∘
        orderedWorldlineRationalFromReal ∘ orderedWorldlineRealRead ∘
          orderedPoissonWorldlinePath := by
  let _ : NeZero L := ⟨hL.ne'⟩
  funext w
  exact (orderedRationalWorldlineEnergy_read (spinSpatialSrc (L := L) (b := b))
    spinSpatialDst (Empty.elim : Empty → Site L) K Empty.elim (orderedPoissonWorldlinePath w)
    (orderedPoissonWorldline_spin_finiteJump w) (fun h : Empty => h.elim)).symm

theorem rodAction_measurable (hL : 0 < L) : Measurable (rodAction L b K) := by
  rw [rodAction_eq_read b K hL]
  apply (orderedRationalWorldlineEnergy_measurable _ _ _ _ _).comp
  exact orderedWorldlineRationalFromReal_measurable.comp
    (Measurable.of_eval fun z => orderedPoissonWorldlinePath_measurable z.1 z.2.val)

theorem rodMarkedMeasure_isProbability (hL : 0 < L) :
    IsProbabilityMeasure (rodMarkedMeasure L b K g) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let _ : IsProbabilityMeasure (orderedUniformPoissonWorldline (Site L) g) :=
    orderedPoissonWorldlineBridge_isProbability _ _ (orderedUniformPoissonTag_sum (Site L))
      g (orderedUniformPoissonRate_tag (Site L) g)
  exact orderedNormalizedGibbsWeight_isProbability_of_bounded _ _
    (rodAction_measurable b K hL) _ (fun w => orderedSignedEnergy_abs_bound
      (spinSpatialSrc (L := L) (b := b)) spinSpatialDst (Empty.elim : Empty → Site L)
      K (orderedPoissonWorldlinePath w) Empty.elim)

theorem rodRead_measurable :
    Measurable (orderedWorldlineRealRead ∘ orderedPoissonWorldlinePath (V := Site L)) :=
  Measurable.of_eval fun z => orderedPoissonWorldlinePath_measurable z.1 z.2.val

theorem rodMeasure_isProbability (hL : 0 < L) :
    IsProbabilityMeasure (rodMeasure L b K g) :=
  (Measure.isProbabilityMeasure_map_iff rodRead_measurable.aemeasurable).mpr
    (rodMarkedMeasure_isProbability b K g hL)

theorem rodMarkedMeasure_flip (hL : 0 < L) :
    (rodMarkedMeasure L b K g).map orderedMarkedSpinFlip = rodMarkedMeasure L b K g := by
  let _ : NeZero L := ⟨hL.ne'⟩
  have hE : rodAction L b K ∘ orderedMarkedSpinFlip = rodAction L b K := by
    funext w
    simp only [Function.comp_apply, rodAction, orderedWorldlineSignedEnergy,
      orderedMarkedSpinFlip_path, spin_not, neg_mul_neg, Fintype.sum_empty]
  have hν : (orderedUniformPoissonWorldline (Site L) g).map orderedMarkedSpinFlip =
      orderedUniformPoissonWorldline (Site L) g :=
    orderedPoissonWorldlineBridge_flip _ _ (orderedUniformPoissonTag_sum (Site L))
  have h := orderedNormalizedGibbsWeight_map (orderedUniformPoissonWorldline (Site L) g)
    orderedMarkedSpinFlip orderedMarkedSpinFlip_measurable (rodAction L b K)
    (rodAction_measurable b K hL)
  rw [hE, hν] at h
  exact h

theorem rodMeasure_flip (hL : 0 < L) :
    (rodMeasure L b K g).map (fun ω z => !(ω z)) = rodMeasure L b K g := by
  let _ : NeZero L := ⟨hL.ne'⟩
  have hm : Measurable (fun (ω : OrderedUnitRodArray (Site L)) z => !(ω z)) :=
    Measurable.of_eval fun z => (measurable_of_countable Bool.not).comp (measurable_pi_apply z)
  have he : (fun (ω : OrderedUnitRodArray (Site L)) z => !(ω z)) ∘
      (orderedWorldlineRealRead ∘ orderedPoissonWorldlinePath) =
      (orderedWorldlineRealRead ∘ orderedPoissonWorldlinePath) ∘ orderedMarkedSpinFlip := by
    funext w z
    exact (orderedMarkedSpinFlip_path w z.1 z.2.val).symm
  unfold rodMeasure
  rw [Measure.map_map hm rodRead_measurable, he, ← Measure.map_map rodRead_measurable
    orderedMarkedSpinFlip_measurable, rodMarkedMeasure_flip b K g hL]

/-- Equivalent description as a normalized tilt on the path space itself. -/
theorem rodMeasure_eq_normalizedGibbsWeight (hL : 0 < L) :
    rodMeasure L b K g = orderedNormalizedGibbsWeight
      ((orderedUniformPoissonWorldline (Site L) g).map
        (orderedWorldlineRealRead ∘ orderedPoissonWorldlinePath))
      (orderedRationalWorldlineEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
        (Empty.elim : Empty → Site L) K Empty.elim ∘ orderedWorldlineRationalFromReal) := by
  unfold rodMeasure rodMarkedMeasure
  rw [rodAction_eq_read b K hL]
  have hm := (orderedRationalWorldlineEnergy_measurable
    (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
    (Empty.elim : Empty → Site L) K Empty.elim).comp
      orderedWorldlineRationalFromReal_measurable
  rw [← orderedNormalizedGibbsWeight_map _ _ rodRead_measurable _ hm, Function.comp_assoc]

/-- The endpoint included in the real-time chart carries exactly the
time-zero reading, almost surely under the interacting measure. -/
theorem rodMeasure_ae_closes (hL : 0 < L) (x : Site L) :
    ∀ᵐ ω ∂rodMeasure L b K g, ω (x, ⟨1, zero_le_one, le_rfl⟩) =
      ω (x, ⟨0, le_rfl, zero_le_one⟩) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let r := orderedUniformPoissonRate (Site L) g
  let p := orderedUniformPoissonTag (Site L)
  let C := orderedPoissonWorldlineCloses (V := Site L)
  let ν := orderedPoissonWorldlineRaw r p
  have hmarks := markedPoissonCircle_ae_timeSupport r p (orderedUniformPoissonTag_sum (Site L)) ∅
  have hraw : ∀ᵐ w ∂ν, ∀ i : Fin w.2.1, 0 ≤ (w.2.2 i).2 := by
    have h := (Measure.quasiMeasurePreserving_snd (μ := orderedFairWorldlineSigns (Site L))
      (ν := markedPoissonCircleLaw r p)).tendsto_ae.eventually hmarks
    exact h.mono fun w hw i => (hw i).1.1
  unfold rodMeasure
  apply (ae_map_iff rodRead_measurable.aemeasurable
    (measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _))).mpr
  unfold rodMarkedMeasure orderedNormalizedGibbsWeight
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ w ∂ProbabilityTheory.cond ν C,
    orderedPoissonWorldlinePath w x 1 = orderedPoissonWorldlinePath w x 0
  filter_upwards [hraw.filter_mono (cond_absolutelyContinuous (μ := ν) (s := C)).ae_le,
    ae_cond_mem orderedPoissonWorldlineCloses_measurable] with w hw hc
  have h0 : orderedWorldlinePrefixCount w.2 x 0 = 0 := by
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun h => (hw i).not_gt h.2)
  have h1 : orderedWorldlinePrefixCount w.2 x 1 % 2 = 0 := hc x
  simp [orderedPoissonWorldlinePath, h0, h1]

theorem rodSpin_measurable (z : Site L × OrderedUnitWorldlineTime) :
    Measurable (fun ω : OrderedUnitRodArray (Site L) => spin (ω z)) :=
  (measurable_of_countable spin).comp (measurable_pi_apply z)

theorem rodSpin_integral (hL : 0 < L) (z : Site L × OrderedUnitWorldlineTime) :
    ∫ ω, spin (ω z) ∂rodMeasure L b K g = 0 := by
  have hm : Measurable (fun (ω : OrderedUnitRodArray (Site L)) a => !(ω a)) :=
    Measurable.of_eval fun a => (measurable_of_countable Bool.not).comp (measurable_pi_apply a)
  have h := integral_map (μ := rodMeasure L b K g) hm.aemeasurable
    (rodSpin_measurable z).aestronglyMeasurable
  simp only [rodMeasure_flip b K g hL, spin_not, integral_neg] at h
  linarith only [h]

/-- A nonconstant bounded measurable observable at every site and time.
This rules out an empty set of Rayleigh quotients. -/
theorem rodSpin_variance (hL : 0 < L) (z : Site L × OrderedUnitWorldlineTime) :
    variance (fun ω => spin (ω z)) (rodMeasure L b K g) = 1 := by
  let _ := rodMeasure_isProbability b K g hL
  have hsq (a : Bool) : spin a ^ 2 = 1 := by cases a <;> norm_num [spin]
  rw [variance_eq_integral (rodSpin_measurable z).aemeasurable, rodSpin_integral b K g hL]
  simp [hsq]

end Law

section Energy

variable {L : ℕ}

/-- The complete paths off site `x`, as a sub-sigma algebra on the
same path space. No reading at `x` is used. -/
@[instance_reducible] def rodExterior (x : Site L) : MeasurableSpace (OrderedUnitRodArray (Site L)) :=
  MeasurableSpace.comap (fun ω : OrderedUnitRodArray (Site L) =>
    (fun z => ω (z.1.val, z.2) : OrderedUnitRodArray {y : Site L // y ≠ x})) inferInstance

theorem rodExterior_le (x : Site L) :
    rodExterior x ≤ (inferInstance : MeasurableSpace (OrderedUnitRodArray (Site L))) := by
  apply Measurable.comap_le
  exact Measurable.of_eval fun z => measurable_pi_apply (z.1.val, z.2)

variable (μ : Measure (OrderedUnitRodArray (Site L))) (f : OrderedUnitRodArray (Site L) → ℝ)

/-- Rate one per complete rod, as in §6.3 and Appendix K.4.2
(pp. 151–152, L5666–5674). The variance is Mathlib's real variance.
There is no division by the number of sites. -/
def rodDirichlet : ℝ :=
  ∑ x : Site L, ∫ ω, condVar (rodExterior x) f μ ω ∂μ

/-- The generator on observables. At rate one, replace each whole
trajectory by a draw conditional on all other trajectories. The
conditional expectation gives the mean value after this update. -/
def rodHeatBathGenerator (ω : OrderedUnitRodArray (Site L)) : ℝ :=
  ∑ x : Site L, ((μ[f | rodExterior x]) ω - f ω)

/-- Ratios of the heat-bath energy to variance, restricted to
bounded measurable real tests of strictly positive variance. -/
def rodRayleighSet : Set ℝ :=
  {r | ∃ f : OrderedUnitRodArray (Site L) → ℝ, Measurable f ∧
    (∃ B : ℝ, ∀ ω, |f ω| ≤ B) ∧ 0 < variance f μ ∧
    r = rodDirichlet μ f / variance f μ}

variable [IsFiniteMeasure μ]

theorem rodDirichlet_eq_sum :
    rodDirichlet μ f = ∑ x : Site L,
      ∫ ω, (f ω - (μ[f | rodExterior x]) ω) ^ 2 ∂μ := by
  unfold rodDirichlet condVar
  apply Finset.sum_congr rfl
  intro x _
  exact integral_condExp (rodExterior_le x)

theorem rodDirichlet_nonneg : 0 ≤ rodDirichlet μ f := by
  rw [rodDirichlet_eq_sum]
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem rodRayleighSet_bddBelow : BddBelow (rodRayleighSet μ) := by
  refine ⟨0, ?_⟩
  rintro r ⟨f, _, _, hv, rfl⟩
  exact div_nonneg (rodDirichlet_nonneg μ f) hv.le

theorem rodTest_memLp (hf : Measurable f) (hb : ∃ B : ℝ, ∀ ω, |f ω| ≤ B) :
    MemLp f 2 μ := by
  obtain ⟨B, hB⟩ := hb
  exact MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all μ fun ω => (Real.norm_eq_abs _).trans_le (hB ω))

/-- A refresh takes a conditional expectation. Its contribution to
the rate-one energy is the mean conditional variance. -/
theorem rod_integral_condVar_eq_neg_refresh (x : Site L) (hf : MemLp f 2 μ) :
    ∫ ω, condVar (rodExterior x) f μ ω ∂μ =
      -∫ ω, f ω * ((μ[f | rodExterior x]) ω - f ω) ∂μ := by
  let P := μ[f | rodExterior x]
  have hp : MemLp P 2 μ := hf.condExp one_le_two
  have hsq : Integrable (P ^ 2) μ := hp.integrable_sq
  have hfp : Integrable (f * P) μ := hf.integrable_mul hp
  have hcross : ∫ ω, (f * P) ω ∂μ = ∫ ω, (P ^ 2) ω ∂μ := by
    rw [← integral_condExp (rodExterior_le x) (f := f * P), sq]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
      stronglyMeasurable_condExp hfp (hf.integrable one_le_two))
  rw [integral_congr_ae (condVar_ae_eq_condExp_sq_sub_sq_condExp (rodExterior_le x) hf),
    integral_sub' integrable_condExp hsq, integral_condExp (rodExterior_le x)]
  change _ - (∫ ω, (P ^ 2) ω ∂μ) = -∫ ω, f ω * (P ω - f ω) ∂μ
  simp_rw [mul_sub]
  change _ = -∫ ω, (f * P) ω - (f * f) ω ∂μ
  rw [integral_sub hfp (hf.integrable_mul hf), neg_sub, ← hcross, sq]

/-- Verification of the rate normalization for every bounded measurable test. -/
theorem rodDirichlet_eq_neg_generator (hf : Measurable f) (hb : ∃ B : ℝ, ∀ ω, |f ω| ≤ B) :
    rodDirichlet μ f = -∫ ω, f ω * rodHeatBathGenerator μ f ω ∂μ := by
  have hf₂ := rodTest_memLp μ f hf hb
  have hi (x : Site L) : Integrable (fun ω => f ω * ((μ[f | rodExterior x]) ω - f ω)) μ :=
    hf₂.integrable_mul ((hf₂.condExp one_le_two).sub hf₂)
  unfold rodHeatBathGenerator rodDirichlet
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun x _ => hi x), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => rod_integral_condVar_eq_neg_refresh μ f x hf₂

end Energy

section Optimality

variable {L : ℕ}

theorem rodSpin_bounded (z : Site L × OrderedUnitWorldlineTime) :
    ∃ B : ℝ, ∀ ω : OrderedUnitRodArray (Site L), |spin (ω z)| ≤ B := by
  refine ⟨1, fun ω => ?_⟩
  cases ω z <;> norm_num [spin]

/-- On the intended domain, positive variance means precisely that
no constant agrees almost everywhere with the test. -/
theorem rodTest_variance_pos_iff (μ : Measure (OrderedUnitRodArray (Site L)))
    [IsProbabilityMeasure μ] (f : OrderedUnitRodArray (Site L) → ℝ)
    (hf : Measurable f) (hb : ∃ B : ℝ, ∀ ω, |f ω| ≤ B) :
    0 < variance f μ ↔ ¬ ∃ c : ℝ, ∀ᵐ ω ∂μ, f ω = c := by
  constructor
  · rintro hv ⟨c, hc⟩
    have he : f =ᵐ[μ] (fun _ => c) := hc
    rw [variance_congr he, variance_eq_integral measurable_const.aemeasurable] at hv
    simp at hv
  · intro h
    refine (variance_nonneg f μ).lt_of_ne ?_
    intro he
    exact h ⟨_, ae_eq_integral_of_variance_eq_zero (rodTest_memLp μ f hf hb) he.symm⟩

theorem rodRayleighSet_nonempty (b : Boundary) (K : ℝ) (g : ℝ≥0) (hL : 0 < L) :
    (rodRayleighSet (rodMeasure L b K g)).Nonempty := by
  let i : Fin L := ⟨0, hL⟩
  let z : Site L × OrderedUnitWorldlineTime := ((i, i), ⟨0, le_rfl, zero_le_one⟩)
  refine ⟨_, (fun ω => spin (ω z)), rodSpin_measurable z, rodSpin_bounded z, ?_, rfl⟩
  rw [rodSpin_variance b K g hL z]
  exact zero_lt_one

/-- All tests, including zero-variance tests, occur in the Poincaré
inequality. The greatest constant exists since a single spin supplies
a finite Rayleigh quotient and the energy is nonnegative. -/
theorem rodRayleighSet_isGreatest (b : Boundary) (K : ℝ) (g : ℝ≥0) (hL : 0 < L) :
    IsGreatest {c : ℝ | ∀ f : OrderedUnitRodArray (Site L) → ℝ,
      Measurable f → (∃ B : ℝ, ∀ ω, |f ω| ≤ B) →
      c * variance f (rodMeasure L b K g) ≤ rodDirichlet (rodMeasure L b K g) f}
      (sInf (rodRayleighSet (rodMeasure L b K g))) := by
  let μ := rodMeasure L b K g
  let _ : IsProbabilityMeasure μ := rodMeasure_isProbability b K g hL
  constructor
  · intro f hf hb
    rcases (variance_nonneg f μ).eq_or_lt with hv | hv
    · change _ * variance f μ ≤ _
      rw [← hv, mul_zero]
      exact rodDirichlet_nonneg μ f
    · exact (le_div_iff₀ hv).mp (csInf_le (rodRayleighSet_bddBelow μ)
        ⟨f, hf, hb, hv, rfl⟩)
  · intro c hc
    apply le_csInf (rodRayleighSet_nonempty b K g hL)
    rintro r ⟨f, hf, hb, hv, rfl⟩
    exact (le_div_iff₀ hv).mpr (hc f hf hb)

theorem rodRayleighSet_sInf_nonneg (b : Boundary) (K : ℝ) (g : ℝ≥0) (hL : 0 < L) :
    0 ≤ sInf (rodRayleighSet (rodMeasure L b K g)) := by
  let _ := rodMeasure_isProbability b K g hL
  apply (rodRayleighSet_isGreatest b K g hL).2
  intro f _ _
  rw [zero_mul]
  exact rodDirichlet_nonneg _ _

/-- A spin at one site is unchanged by conditional expectation given
the complement of any other site. -/
theorem rodSpin_measurable_exterior (x : Site L) (z : Site L × OrderedUnitWorldlineTime)
    (hx : z.1 ≠ x) :
    Measurable[rodExterior x] (fun ω => spin (ω z)) := by
  let r : OrderedUnitRodArray (Site L) → OrderedUnitRodArray {y : Site L // y ≠ x} :=
    fun ω a => ω (a.1.val, a.2)
  let a : {y : Site L // y ≠ x} × OrderedUnitWorldlineTime := (⟨z.1, hx⟩, z.2)
  have hm : Measurable[rodExterior x] r := comap_measurable r
  exact (measurable_of_countable spin).comp ((measurable_pi_apply a).comp hm)

theorem rodSpin_dirichlet_le_variance (μ : Measure (OrderedUnitRodArray (Site L)))
    [IsProbabilityMeasure μ] (z : Site L × OrderedUnitWorldlineTime) :
    rodDirichlet μ (fun ω => spin (ω z)) ≤ variance (fun ω => spin (ω z)) μ := by
  let f (ω : OrderedUnitRodArray (Site L)) := spin (ω z)
  have hf : MemLp f 2 μ := rodTest_memLp μ _ (rodSpin_measurable z) (rodSpin_bounded z)
  change rodDirichlet μ f ≤ variance f μ
  unfold rodDirichlet
  rw [Finset.sum_eq_single_of_mem z.1 (Finset.mem_univ _)]
  · have h := integral_condVar_add_variance_condExp (rodExterior_le z.1) hf
    exact (le_add_of_nonneg_right (variance_nonneg _ _)).trans h.le
  · intro x _ hx
    have hm : StronglyMeasurable[rodExterior x] f :=
      (rodSpin_measurable_exterior x z hx.symm).stronglyMeasurable
    have h := integral_condVar_add_variance_condExp (rodExterior_le x) hf
    rw [condExp_of_stronglyMeasurable (rodExterior_le x) hm (hf.integrable one_le_two)] at h
    exact add_right_cancel (h.trans (zero_add _).symm)

theorem rodRayleighSet_sInf_le_one (b : Boundary) (K : ℝ) (g : ℝ≥0) (hL : 0 < L) :
    sInf (rodRayleighSet (rodMeasure L b K g)) ≤ 1 := by
  let _ := rodMeasure_isProbability b K g hL
  let i : Fin L := ⟨0, hL⟩
  let z : Site L × OrderedUnitWorldlineTime := ((i, i), ⟨0, le_rfl, zero_le_one⟩)
  have h := ((rodRayleighSet_isGreatest b K g hL).1 _ (rodSpin_measurable z)
    (rodSpin_bounded z)).trans (rodSpin_dirichlet_le_variance _ z)
  rw [rodSpin_variance b K g hL, mul_one] at h
  exact h

/-- The infimum for the real parameter interface. On the source
domain, the nonnegative rate used in the definition is exactly `g`.
The optimality statement includes constant tests and both boundaries. -/
theorem rodHeatBath_sInf_characterization (L : ℕ) (b : Boundary) (K g : ℝ)
    (hL : 0 < L) (hg : 0 < g) :
    let μ := rodMeasure L b K ⟨g, hg.le⟩
    let γ := sInf (rodRayleighSet (rodMeasure L b K g.toNNReal))
    IsProbabilityMeasure μ ∧ (rodRayleighSet μ).Nonempty ∧
    0 ≤ γ ∧ γ ≤ 1 ∧
    IsGreatest {c : ℝ | ∀ f : OrderedUnitRodArray (Site L) → ℝ,
      Measurable f → (∃ B : ℝ, ∀ ω, |f ω| ≤ B) →
      c * variance f μ ≤ rodDirichlet μ f} γ := by
  have hrate : g.toNNReal = ⟨g, hg.le⟩ := NNReal.eq (Real.coe_toNNReal _ hg.le)
  rw [hrate]
  exact ⟨rodMeasure_isProbability b K _ hL, rodRayleighSet_nonempty b K _ hL,
    rodRayleighSet_sInf_nonneg b K _ hL, rodRayleighSet_sInf_le_one b K _ hL,
    rodRayleighSet_isGreatest b K _ hL⟩

end Optimality

end TFIMCKG
