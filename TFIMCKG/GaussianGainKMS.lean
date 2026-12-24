module

public import TFIMCKG.GaussianModular
public import TFIMCKG.GaussianLinearity
public import TFIMCKG.GibbsSquareRoot
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The completely positive gain terms of the literal Gaussian CKG generator
intertwine the Gibbs sandwich on states and observables. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The jump after absorbing the square root of the transition weight. -/
def gaussianWeightedJump (Q S : Matrix n n ℂ) (z : ℝ) : Matrix n n ℂ :=
  Real.sqrt (gaussianWeight z) • gaussianJump Q S z

/-- The exact relation needed to move a weighted jump through the Boltzmann half-weight. -/
theorem boltzmannHalf_mul_weightedJump_adjoint {Q S : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hS : S.IsHermitian) (z : ℝ) :
    NormedSpace.exp ((-1 / 2 : ℂ) • Q) * (gaussianWeightedJump Q S z)ᴴ =
      gaussianWeightedJump Q S (-z - 1) * NormedSpace.exp ((-1 / 2 : ℂ) • Q) := by
  let A : Matrix n n ℂ := (1 / 2 : ℂ) • Q
  have he : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hA : (-1 / 2 : ℂ) • Q = -A := by
    dsimp [A]
    rw [← neg_smul, neg_div]
  have hm := gaussianJump_weighted_modular_reverse hQ hS z
  change NormedSpace.exp ((-1 / 2 : ℂ) • Q) * (gaussianWeightedJump Q S z)ᴴ *
    NormedSpace.exp A = gaussianWeightedJump Q S (-z - 1) at hm
  rw [hA] at hm ⊢
  have heq := congrArg (fun M : Matrix n n ℂ => M * NormedSpace.exp (-A)) hm
  simpa only [mul_assoc, he, mul_one] using heq

/-- The same weighted-jump intertwining for the normalized Gibbs square root. -/
theorem gibbsSqrt_mul_weightedJump_adjoint [Nonempty n]
    {Q S : Matrix n n ℂ} (hQ : Q.IsHermitian) (hS : S.IsHermitian) (z : ℝ) :
    gibbsSqrt Q hQ * (gaussianWeightedJump Q S z)ᴴ =
      gaussianWeightedJump Q S (-z - 1) * gibbsSqrt Q hQ := by
  have hsmul : -((1 / 2 : ℝ) • Q) = (-1 / 2 : ℂ) • Q := by
    rw [← neg_smul]
    change ((↑(-(1 / 2 : ℝ)) : ℂ)) • Q = (-1 / 2 : ℂ) • Q
    congr 1
    norm_num
  rw [gibbsSqrt, gibbsWeight, hsmul, Matrix.smul_mul, Matrix.mul_smul,
    boltzmannHalf_mul_weightedJump_adjoint hQ hS]

omit [Fintype n] [DecidableEq n] in
private theorem integral_reflect {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) :
    (∫ z : ℝ, f (-z - 1)) = ∫ z : ℝ, f z := by
  simpa only [sub_eq_add_neg] using
    (integral_neg_eq_self (fun z : ℝ => f (z + -1)) volume).trans
      (integral_add_right_eq_self f (-1))

/-- The gain integrand in the literal generator equals the weighted jump form. -/
theorem gaussian_weighted_gain_state (Q S A : Matrix n n ℂ) (z : ℝ) :
    gaussianWeightedJump Q S z * A * (gaussianWeightedJump Q S z)ᴴ =
      gaussianWeight z • (gaussianJump Q S z * A * (gaussianJump Q S z)ᴴ) := by
  simp only [gaussianWeightedJump, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← pow_two, Real.sq_sqrt (gaussianWeight_pos z).le]

/-- The adjoint gain integrand also equals the weighted jump form. -/
theorem gaussian_weighted_gain_observable (Q S A : Matrix n n ℂ) (z : ℝ) :
    (gaussianWeightedJump Q S z)ᴴ * A * gaussianWeightedJump Q S z =
      gaussianWeight z • ((gaussianJump Q S z)ᴴ * A * gaussianJump Q S z) := by
  simp only [gaussianWeightedJump, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← pow_two, Real.sq_sqrt (gaussianWeight_pos z).le]

/-- The completely positive gain in the state evolution on the Gibbs
sandwich of an observable is the Gibbs sandwich of the adjoint gain.
This identity is for the original frequency integral and one Hermitian
proposal; a finite sum of such identities treats the full proposal family. -/
theorem gaussian_gain_gibbs_sandwich [Nonempty n] {Q S : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (hS : S.IsHermitian) (A : Matrix n n ℂ) :
    let R := gibbsSqrt Q hQ
    (∫ z : ℝ, gaussianWeight z • (gaussianJump Q S z * (R * A * R) * (gaussianJump Q S z)ᴴ)) =
      R * (∫ z : ℝ, gaussianWeight z • ((gaussianJump Q S z)ᴴ * A * gaussianJump Q S z)) * R := by
  let R := gibbsSqrt Q hQ
  let T := gaussianWeightedJump Q S
  let F (z : ℝ) := gaussianWeight z • ((gaussianJump Q S z)ᴴ * A * gaussianJump Q S z)
  have hf :=
    integrable_weighted_gaussianJump hQ S (fun J => Jᴴ * A * J) (by fun_prop)
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    (LinearMap.mulLeftRight ℝ (R, R)).toContinuousLinearMap
  have hL (X : Matrix n n ℂ) : L X = R * X * R := rfl
  have hR : Rᴴ = R := (gibbsSqrt_posDef Q hQ).isHermitian.eq
  have hmove (z : ℝ) : R * (T z)ᴴ = T (-z - 1) * R :=
    gibbsSqrt_mul_weightedJump_adjoint hQ hS z
  have hmove' (z : ℝ) : T z * R = R * (T (-z - 1))ᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR] using
      congrArg Matrix.conjTranspose (hmove z)
  change _ = R * (∫ z : ℝ, F z) * R
  simp_rw [← gaussian_weighted_gain_state]
  change _ = L (∫ z : ℝ, F z)
  have hcomm : (∫ z : ℝ, L (F z)) = L (∫ z : ℝ, F z) :=
    L.integral_comp_comm (φ := F) hf
  rw [← hcomm, ← integral_reflect (fun z => L (F z))]
  apply integral_congr_ae
  filter_upwards with z
  rw [hL]
  dsimp only [F]
  rw [← gaussian_weighted_gain_observable]
  change T z * (R * A * R) * (T z)ᴴ = R * ((T (-z - 1))ᴴ * A * T (-z - 1)) * R
  calc
    _ = (T z * R) * A * (R * (T z)ᴴ) := by simp only [mul_assoc]
    _ = (R * (T (-z - 1))ᴴ) * A * (T (-z - 1) * R) :=
      congrArg₂ (fun X Y : Matrix n n ℂ => X * A * Y) (hmove' z) (hmove z)
    _ = _ := by simp only [mul_assoc]

end TFIMCKG
