module

public import TFIMCKG.Unconditional.Correspondence.RightRods
public import TFIMCKG.NewResults.Thermal.Normalize
import TFIMCKG.OrderedClassicalBorn
import TFIMCKG.OrderedTrotterKernel

/-!
# Absolute normalization of the continuum trajectory tilt

On every finite mesh the exponential of the spatial action changes the
purely temporal Ising weight into the interacting weight. The two absolute
Trotter limits have the same transfer prefactor. At zero spatial coupling
the diagonal entries of the transverse exponential give the bare partition
function exactly.
-/

public section
namespace TFIMCKG

open Filter MeasureTheory
open scoped NNReal Topology

section Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (s d : E → V)

/-- Each site contributes an independent factor `2 cosh g` to the
ordinary trace when all spatial couplings vanish. -/
theorem partitionFunction_graphTFIM_zero (g : ℝ) :
    partitionFunction (graphTFIM s d (fun _ => 0) g) = (2 * Real.cosh g) ^ Fintype.card V := by
  have hQ : -graphTFIM s d (fun _ => 0) g = (g : ℂ) • ∑ x : V, pauliX x := by
    simp only [graphTFIM, graphBondEnergy, zero_mul, Finset.sum_const_zero, neg_zero,
      Complex.ofReal_zero, Matrix.diagonal_zero, zero_add, Complex.ofReal_neg, neg_smul, neg_neg]
    rw [Subsingleton.elim (fun a b : V => Classical.propDecidable (a = b))
      (inferInstance : DecidableEq V)]
  rw [partitionFunction, gibbsWeight, hQ]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, transverseExp_apply, Complex.ofReal_re]
  simp [transverseKernelFactor, SpinConfig, mul_pow]

omit [DecidableEq V] in
private theorem rodMesh_weight (M : ℕ) (K g : ℝ) (a : SpinConfig (GraphFKVertex V M)) :
    disorderedIsingWeight (graphFKSrc s) (graphFKDst d)
        (graphFKCoupling M (fun _ => 0) g) (fun _ => 0) a *
      Real.exp (orderedWorldlineSignedMeshEnergy M s d (Empty.elim : Empty → V) K Empty.elim a) =
    disorderedIsingWeight (graphFKSrc s) (graphFKDst d)
      (graphFKCoupling M (fun _ => K) g) 0 a := by
  simp only [disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one, fkSpinWeight, ← Real.exp_sum, orderedWorldlineSignedMeshEnergy,
    Fintype.sum_empty, add_zero, ← Real.exp_add]
  apply congrArg Real.exp
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [graphFKCoupling, graphFKSrc, graphFKDst, Fintype.sum_prod_type, add_comm]

private theorem rodMesh_exp_mean (M : ℕ) (K g : ℝ) :
    disorderedIsingMean (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _ => 0) g)
      (fun _ => 0) (fun a => Real.exp (orderedWorldlineSignedMeshEnergy M s d
        (Empty.elim : Empty → V) K Empty.elim a)) =
    Real.exp (fieldLogZ (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _ => K) g) 0) /
      Real.exp (fieldLogZ (graphFKSrc s) (graphFKDst d) (graphFKCoupling M (fun _ => 0) g) 0) := by
  rw [fieldLogZ, fieldLogZ,
    Real.exp_log (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)),
    Real.exp_log (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _))]
  unfold disorderedIsingMean disorderedLawMean disorderedSpinNormalized
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, rodMesh_weight]
  rfl

variable [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The continuum tilt of the unweighted periodic Poisson reference gives
the interacting trace divided by the exact bare partition. -/
theorem orderedUniformPoissonWorldline_integral_exp_energy (K : ℝ) (g : ℝ≥0) (hg : 0 < (g : ℝ)) :
    (∫ w, Real.exp (orderedWorldlineSignedEnergy s d (Empty.elim : Empty → V) K
        (orderedPoissonWorldlinePath w) Empty.elim) ∂orderedUniformPoissonWorldline V g) =
      partitionFunction (graphTFIM s d (fun _ => K) g) / (2 * Real.cosh g) ^ Fintype.card V := by
  let ν := orderedUniformPoissonWorldline V g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g)
  let c : Empty → V := Empty.elim
  let ext : Empty → ℝ → Bool := Empty.elim
  let F (M : ℕ) (a : SpinConfig (GraphFKVertex V M)) :=
    Real.exp (orderedWorldlineSignedMeshEnergy M s d c K ext a)
  obtain ⟨H⟩ := orderedPoissonPhysicalSignedRiemann ν s d c K ext (fun i => i.elim)
  have hlim : Tendsto (fun M =>
      ∫ w, F M (orderedWorldlineRead orderedPoissonWorldlinePath M w) ∂ν) atTop
      (𝓝 (∫ w, Real.exp (orderedWorldlineSignedEnergy s d c K
        (orderedPoissonWorldlinePath w) ext) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp H.C)
    · exact fun M => (Real.measurable_exp.comp (H.measMesh M)).aestronglyMeasurable
    · exact integrable_const _
    · intro M
      filter_upwards [H.boundMesh M] with w hw
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp hw).2
    · filter_upwards [H.limitEnergy] with w hw
      exact hw.rexp
  have h0 := orderedWorldlineUnweightedMeshRegistration_actualPoisson s d
    (orderedUniformPoissonRate V g) (orderedUniformPoissonTag V)
    (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g) hg
  rw [← partitionFunction_graphTFIM_zero s d]
  refine tendsto_nhds_unique hlim ?_
  have ht := (graphSpinPartition_tendsto s d (fun _ => K) g hg).div
    (graphSpinPartition_tendsto s d (fun _ => 0) g hg)
    (partitionFunction_pos _ (graphTFIM_isHermitian _ _ _ _)).ne'
  refine ht.congr fun M => ?_
  rw [Pi.div_apply, mul_div_mul_left _ _ (pow_ne_zero _ (graphTransferConstant_pos V M g).ne')]
  exact ((h0 M (F M)).trans (rodMesh_exp_mean s d M K g)).symm

end Graph

section Square

variable {L : ℕ} (b : Boundary) (K : ℝ) (g : ℝ≥0)

/-- The carrier of the spatial graph consists of the very same unordered
bonds as the Hamiltonian, including on the smallest periodic squares. -/
theorem graphTFIM_spinSpatial_eq_hamiltonian (L : ℕ) (b : Boundary) (K g : ℝ) :
    graphTFIM (spinSpatialSrc (L := L) (b := b)) spinSpatialDst (fun _ => K) g =
      hamiltonian L b K g := by
  have he (a : SpinConfig (Site L)) :
      graphBondEnergy (spinSpatialSrc (b := b)) spinSpatialDst (fun _ => K) a =
        K * bondSum b a := by
    have h := fkSpatialSpinWeight_eq_boltzmann L b K a
    rw [fkSpinWeight, ← Real.exp_sum, Real.exp_injective.eq_iff] at h
    exact h
  unfold graphTFIM hamiltonian
  simp only [he, neg_mul]
  congr!

/-- The exact divisor in the definition of the Gibbs tilt on marked samples. -/
theorem integral_exp_rodAction (hL : 0 < L) (hg : 0 < (g : ℝ)) :
    (∫ w, Real.exp (rodAction L b K w) ∂orderedUniformPoissonWorldline (Site L) g) =
      (NormedSpace.exp (-hamiltonian L b K g)).trace.re / (2 * Real.cosh g) ^ (L ^ 2) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  have h := orderedUniformPoissonWorldline_integral_exp_energy
    (spinSpatialSrc (L := L) (b := b)) spinSpatialDst K g hg
  rw [graphTFIM_spinSpatial_eq_hamiltonian, card_site] at h
  exact h

/-- The same absolute normalization for trajectories read through the
observation time, with the spatial action written as time integrals. -/
theorem integral_exp_rodRightAction (hL : 0 < L) (hg : 0 < (g : ℝ)) :
    (∫ w, Real.exp (orderedWorldlineSignedEnergy (spinSpatialSrc (L := L) (b := b))
        spinSpatialDst (Empty.elim : Empty → Site L) K (rodRightPath w) Empty.elim)
        ∂orderedUniformPoissonWorldline (Site L) g) =
      (NormedSpace.exp (-hamiltonian L b K g)).trace.re / (2 * Real.cosh g) ^ (L ^ 2) := by
  simp_rw [← rodAction_eq_rightPath]
  exact integral_exp_rodAction b K g hL hg

/-- In the physical right-read chart, the normalized Gibbs law has the
same explicit divisor. The measurable energy agrees with the integrated
action on every marked realization by `rodAction_eq_rightRead`. -/
theorem rodMeasure_eq_rightDensity (hL : 0 < L) (hg : 0 < (g : ℝ)) :
    let μ := (orderedUniformPoissonWorldline (Site L) g).map
      (orderedWorldlineRealRead ∘ rodRightPath)
    let A := orderedRationalWorldlineEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
      (Empty.elim : Empty → Site L) K Empty.elim ∘ orderedWorldlineRationalFromReal
    rodMeasure L b K g = μ.withDensity (fun ω => ENNReal.ofReal
      (Real.exp (A ω) / ((NormedSpace.exp (-hamiltonian L b K g)).trace.re /
        (2 * Real.cosh g) ^ (L ^ 2)))) := by
  intro μ A
  have hm : Measurable A := (orderedRationalWorldlineEnergy_measurable
    (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
    (Empty.elim : Empty → Site L) K Empty.elim).comp
      orderedWorldlineRationalFromReal_measurable
  have hZ : (∫ ω, Real.exp (A ω) ∂μ) =
      (NormedSpace.exp (-hamiltonian L b K g)).trace.re / (2 * Real.cosh g) ^ (L ^ 2) := by
    unfold μ
    rw [integral_map (f := fun ω => Real.exp (A ω)) rodRightRead_measurable.aemeasurable
      (Real.measurable_exp.comp hm).aestronglyMeasurable]
    rw [← integral_exp_rodAction b K g hL hg, rodAction_eq_rightRead b K hL]
    rfl
  rw [rodMeasure_eq_rightGibbsWeight b K g hL, orderedNormalizedGibbsWeight, hZ]

end Square

end TFIMCKG
