module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TFIMCKG.GaussianExactGap
public import TFIMCKG.GaussianLocalParent
public import TFIMCKG.EntropyProduction
import TFIMCKG.ExteriorRegionalGaussianProduction
import TFIMCKG.ExteriorTiltedRegisterGapBridge
import TFIMCKG.ExteriorRegionalRelaxationDuality

/-!
# Gibbs centering and entropy production

The square-root step of Proposition 2.6(vi), p. 13, L0530. We use the unit
coefficient from the Gaussian parent comparison (deviation D1).
-/

public section

namespace TFIMCKG

open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

/-- The square-root overlap of faithful states belongs to the closed unit interval. -/
theorem FaithfulDensityMatrix.sqrt_overlap_mem_Icc {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : FaithfulDensityMatrix n) :
    (CFC.sqrt σ.matrix * CFC.sqrt ρ.matrix).trace.re ∈ Set.Icc (0 : ℝ) 1 := by
  have hσ := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ.matrix)
  constructor
  · have h := matrix_weighted_trace_mono hσ (CFC.sqrt_nonneg ρ.matrix)
    rwa [mul_zero, Matrix.trace_zero, Complex.zero_re] at h
  · have h := norm_inner_le_norm (𝕜 := ℂ) (gaussianVectorizeEquiv n (CFC.sqrt σ.matrix))
      (gaussianVectorizeEquiv n (CFC.sqrt ρ.matrix))
    rw [gaussianVectorize_inner, gaussianHSPairing, hσ.isHermitian.eq,
      exterior_gaussianVec_norm_eq_HS, exterior_gaussianVec_norm_eq_HS,
      exterior_faithful_sqrt_hs, exterior_faithful_sqrt_hs, one_mul] at h
    exact (Complex.re_le_norm _).trans h

/-- Rayleigh's inequality applied after removing the Gibbs component.
The parent energy is unchanged by this projection. -/
theorem tfimGaussianKMSGap_mul_variance_le_parentForm
    (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L)
    (Y : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
    let Ω := tfimGaussianGibbsVector L b K g
    let x := gaussianVectorizeEquiv _ Y
    tfimGaussianKMSGap L b K g * (‖x‖ ^ 2 - ‖inner ℂ Ω x‖ ^ 2) ≤
      gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y := by
  intro Ω x
  let T := tfimGaussianVectorGenerator L b K g
  let c := inner ℂ Ω x
  let z := x - c • Ω
  have hΩ : ‖Ω‖ = 1 := tfimGaussianGibbsVector_unit b K g
  have hz : inner ℂ Ω z = 0 := by
    unfold z
    rw [inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hΩ, RCLike.ofReal_one, one_pow, mul_one]
    exact sub_self c
  have hnorm : ‖x‖ ^ 2 - ‖c‖ ^ 2 = ‖z‖ ^ 2 := by
    have horth : inner ℂ z (c • Ω) = 0 := by
      rw [inner_smul_right, inner_eq_zero_symm.mp hz, mul_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [show z + c • Ω = x from sub_add_cancel _ _, norm_smul, hΩ, mul_one] at h
    rw [sq, sq, sq, h, add_sub_cancel_right]
  have hTΩ : T Ω = 0 := by
    unfold T Ω tfimGaussianVectorGenerator tfimGaussianGibbsVector
    rw [gaussianVectorGenerator_vec,
      gaussianDoubledGenerator_gibbsSqrt _ _ (pauliProposals_isHermitian L), map_zero]
  have hsym : T.IsSymmetric :=
    gaussianVectorGenerator_isSymmetric _ _ (pauliProposals_isHermitian L)
  have henergy : inner ℂ z (T z) = inner ℂ x (T x) := by
    unfold z
    rw [map_sub, map_smul, hTΩ, smul_zero, sub_zero, inner_sub_left,
      inner_smul_left, ← hsym Ω x, hTΩ, inner_zero_left, mul_zero, sub_zero]
  calc
    _ = tfimGaussianKMSGap L b K g * ‖z‖ ^ 2 := congrArg _ hnorm
    _ ≤ -(inner ℂ z (T z)).re :=
      (tfimGaussianKMSGap_characterization L b K g hL).2.2.1 z hz
    _ = -(inner ℂ x (T x)).re := by rw [henergy]
    _ = _ := exterior_tilt_vector_parent_energy (hamiltonian_isHermitian L b K g)
      (pauliProposals L) (pauliProposals_isHermitian L) Y

/-- The unit-coefficient bound of L0530 for the TFIM Gaussian generator. -/
theorem tfimGaussianKMSGap_mul_one_sub_sqrt_overlap_sq_le_production
    (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L)
    (ρ : FaithfulDensityMatrix (SpinConfig (Site L))) :
    let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
    let a := (CFC.sqrt σ.matrix * CFC.sqrt ρ.matrix).trace.re
    tfimGaussianKMSGap L b K g * (1 - a ^ 2) ≤
      gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ := by
  intro σ a
  let Y := CFC.sqrt ρ.matrix
  let x := gaussianVectorizeEquiv _ Y
  have hx : ‖x‖ = 1 :=
    (exterior_gaussianVec_norm_eq_HS Y).trans (exterior_faithful_sqrt_hs ρ)
  have ha : inner ℂ (tfimGaussianGibbsVector L b K g) x = (a : ℂ) := by
    have hσ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ.matrix)).isHermitian
    have hρ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian
    unfold tfimGaussianGibbsVector x
    rw [← exterior_tilt_gibbs_sqrt_cfc, gaussianVectorize_inner, gaussianHSPairing, hσ.eq]
    exact (exterior_regional_hermitian_trace_pair_real hσ hρ).symm
  have h := tfimGaussianKMSGap_mul_variance_le_parentForm L b K g hL Y
  dsimp only at h
  rw [hx, one_pow, ha, Complex.sq_norm, Complex.normSq_ofReal, ← sq] at h
  exact h.trans (exterior_regional_gaussian_production_ge_parent
    (hamiltonian_isHermitian L b K g) (pauliProposals L) (pauliProposals_isHermitian L) ρ)

end TFIMCKG
