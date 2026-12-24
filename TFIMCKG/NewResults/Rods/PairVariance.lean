module

public import TFIMCKG.NewResults.Rods.PairPositive
public import TFIMCKG.GaussianFiniteGap
import TFIMCKG.ExteriorTiltedRegisterGapBridge
import TFIMCKG.GaussianCutOperatorNorm
import TFIMCKG.PhysicalSweepRayleigh

/-!
# Two-slice moments and the Gibbs projection

Appendix L.2.7, pp. 160–161, L5877. These are finite sums over endpoint
pairs. Identifying their weights with the pushforward of the period-one
rod measure is a separate step.
-/

public section

namespace TFIMCKG

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

variable (L : ℕ) (b : Boundary) (K : ℝ) {g : ℝ}

/-- The normalized square root vectorizes to the Gibbs vector used in
the Gaussian gap comparison. -/
theorem tfim_sqrt_gibbsDensity_vectorize (g : ℝ) :
    gaussianVectorizeEquiv _ (CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix) =
      tfimGaussianGibbsVector L b K g := by
  rw [exterior_tilt_gibbs_sqrt_cfc]
  rfl

/-- The squared entry norms have total mass one. -/
theorem tfim_pair_weights_sum (g : ℝ) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    ∑ y, ∑ x, ‖S y x‖ ^ 2 = 1 := by
  intro S
  change gaussianHSNormSq S = 1
  rw [← gaussianVectorize_norm_sq, tfim_sqrt_gibbsDensity_vectorize,
    tfimGaussianGibbsVector_unit, one_pow]

variable (hg : 0 < g) (Y : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ)

include hg in
private theorem tfim_pair_denominator_ne_zero (y x : SpinConfig (Site L)) :
    CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix y x ≠ 0 := by
  intro h
  have hp := (tfim_sqrt_gibbsDensity_apply_pos L b K hg y x).2
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl _ hp

include hg in
/-- The weighted complex mean is the Hilbert–Schmidt pairing in the
column-first Gaussian coordinates. -/
theorem tfim_pair_mean :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    ∑ y, ∑ x, ((‖S y x‖ ^ 2 : ℝ) : ℂ) * (Y y x / S y x) =
      inner ℂ (tfimGaussianGibbsVector L b K g) (gaussianVectorizeEquiv _ Y) := by
  intro S
  rw [← tfim_sqrt_gibbsDensity_vectorize, gaussianVectorize_inner, gaussianHSPairing,
    Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.ofReal_pow, ← Complex.conj_mul',
    mul_assoc, mul_div_cancel₀ _ (tfim_pair_denominator_ne_zero L b K hg y x)]

include hg in
/-- Centering the quotient by any constant amounts to subtracting the
corresponding multiple of the normalized Gibbs vector. -/
theorem tfim_pair_sq_error (z : ℂ) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    ∑ y, ∑ x, ‖S y x‖ ^ 2 * ‖Y y x / S y x - z‖ ^ 2 =
      ‖gaussianVectorizeEquiv _ Y - z • tfimGaussianGibbsVector L b K g‖ ^ 2 := by
  intro S
  rw [← tfim_sqrt_gibbsDensity_vectorize, ← map_smul, ← map_sub,
    gaussianVectorize_norm_sq, gaussianHSNormSq]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_pow, ← norm_mul, mul_sub,
    mul_div_cancel₀ _ (tfim_pair_denominator_ne_zero L b K hg y x), mul_comm (S y x) z,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

variable (hY : ‖gaussianVectorizeEquiv _ Y‖ = 1)

include hg hY in
/-- A unit Hilbert–Schmidt test has second moment one for the pair weights. -/
theorem tfim_pair_second_moment :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    ∑ y, ∑ x, ‖S y x‖ ^ 2 * ‖Y y x / S y x‖ ^ 2 = 1 := by
  simpa only [sub_zero, zero_smul, hY, one_pow] using tfim_pair_sq_error L b K hg Y 0

private theorem unit_projection_sq_error {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (z : ℂ) :
    ‖v - z • u‖ ^ 2 = 1 - ‖inner ℂ u v‖ ^ 2 + ‖inner ℂ u v - z‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), norm_smul, hu, hv,
    inner_smul_right, ← inner_conj_symm v u, RCLike.inner_apply]
  ring

include hg hY in
/-- Appendix L, L5877. The finite weighted variance, centered at the actual
pair mean, is exactly the deficit in the rod comparison. -/
theorem tfim_pair_variance :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    let m := ∑ y, ∑ x, ((‖S y x‖ ^ 2 : ℝ) : ℂ) * (Y y x / S y x)
    ∑ y, ∑ x, ‖S y x‖ ^ 2 * ‖Y y x / S y x - m‖ ^ 2 =
      1 - ‖inner ℂ (tfimGaussianGibbsVector L b K g) (gaussianVectorizeEquiv _ Y)‖ ^ 2 := by
  dsimp only
  rw [tfim_pair_mean L b K hg Y, tfim_pair_sq_error L b K hg Y,
    unit_projection_sq_error (tfimGaussianGibbsVector_unit b K g) hY,
    sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]

include hY in
/-- The same deficit is the attained minimum of squared distances to
complex scalar multiples of the Gibbs vector. -/
theorem tfim_gibbs_projection_isLeast (g : ℝ) :
    let Ω := tfimGaussianGibbsVector L b K g
    let v := gaussianVectorizeEquiv _ Y
    IsLeast (Set.range fun z : ℂ => ‖v - z • Ω‖ ^ 2) (1 - ‖inner ℂ Ω v‖ ^ 2) := by
  intro Ω v
  have h := unit_projection_sq_error (u := Ω) (v := v) (tfimGaussianGibbsVector_unit b K g) hY
  constructor
  · refine ⟨inner ℂ Ω v, ?_⟩
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using h (inner ℂ Ω v)
  · rintro _ ⟨z, rfl⟩
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (h z).symm

end TFIMCKG
