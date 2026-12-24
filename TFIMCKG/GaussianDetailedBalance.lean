module

public import TFIMCKG.GaussianLossSplit
public import TFIMCKG.GaussianGainKMS
public import TFIMCKG.GaussianHeisenberg
public import Mathlib.Tactic.Abel

/-! Detailed balance for the literal Gaussian CKG frequency integrals. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {ι : Type*} [Fintype ι]

private def stateGain (Q : Matrix n n ℂ) (p : ι → Matrix n n ℂ)
    (A : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a : ι, ∫ z : ℝ, gaussianWeight z •
    (gaussianJump Q (p a) z * A * (gaussianJump Q (p a) z)ᴴ)

private def obsGain (Q : Matrix n n ℂ) (p : ι → Matrix n n ℂ)
    (A : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a : ι, ∫ z : ℝ, gaussianWeight z •
    ((gaussianJump Q (p a) z)ᴴ * A * gaussianJump Q (p a) z)

private theorem coherent_coefficient :
    Complex.I * (Complex.I / 2) = -(1/2 : ℂ) := by
  rw [← mul_div_assoc, Complex.I_mul_I]
  ring

private theorem state_split {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    let T := gaussianRateOperator Q p
    let B := bohrMultiplier hQ (fun ω => (Real.tanh (ω/4) : ℂ)) T
    gaussianGenerator hQ p A =
      stateGain Q p A + (-(1/2 : ℂ)) • ((T-B)*A + A*(T+B)) := by
  have hterm (a : ι) := integral_gaussian_dissipation_split hQ (p a) A
    (fun J => J*A*Jᴴ) (by fun_prop)
  simp only [gaussianGenerator, gaussianCoherent, gaussianRateOperator, stateGain]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← Matrix.sum_mul, ← Matrix.mul_sum]
  have hi : (-Complex.I) * (Complex.I/2) = (1/2 : ℂ) := by
    rw [neg_mul, coherent_coefficient, neg_neg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul,
    hi, Matrix.sub_mul, Matrix.mul_add, neg_smul]
  abel

private theorem obs_split {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    let T := gaussianRateOperator Q p
    let B := bohrMultiplier hQ (fun ω => (Real.tanh (ω/4) : ℂ)) T
    gaussianHeisenberg hQ p A =
      obsGain Q p A + (-(1/2 : ℂ)) • ((T+B)*A + A*(T-B)) := by
  have hterm (a : ι) := integral_gaussian_dissipation_split hQ (p a) A
    (fun J => Jᴴ*A*J) (by fun_prop)
  simp only [gaussianHeisenberg, heisenbergJumpDissipator, gaussianCoherent,
    gaussianRateOperator, obsGain]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← Matrix.sum_mul, ← Matrix.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul,
    coherent_coefficient, Matrix.add_mul, Matrix.mul_sub, neg_smul]
  abel

/-- KMS detailed balance in its state/observable intertwining form
`L_*(√σ A √σ) = √σ L(A) √σ` for the original Gaussian generator. -/
theorem gaussianGenerator_gibbs_intertwining [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian)
    (A : Matrix n n ℂ) :
    let S := gibbsSqrt Q hQ
    gaussianGenerator hQ p (S*A*S) = S * gaussianHeisenberg hQ p A * S := by
  let S := gibbsSqrt Q hQ
  let T := gaussianRateOperator Q p
  let B := bohrMultiplier hQ (fun ω => (Real.tanh (ω/4) : ℂ)) T
  have hGain : stateGain Q p (S*A*S) = S * obsGain Q p A * S := by
    unfold stateGain obsGain
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    exact gaussian_gain_gibbs_sandwich hQ (hp a) A
  change gaussianGenerator hQ p (S*A*S) = S * gaussianHeisenberg hQ p A * S
  rw [state_split, obs_split, hGain]
  let X := obsGain Q p A
  let D := (T+B)*A + A*(T-B)
  let E := (T-B)*(S*A*S) + (S*A*S)*(T+B)
  have hs : S * D * S = E := gaussian_loss_sandwich hQ T A
  change S*X*S + (-(1/2 : ℂ)) • E =
    S*(X + (-(1/2 : ℂ)) • D)*S
  rw [← hs]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The normalized faithful Gibbs state is stationary for the exact generator. -/
theorem gaussianGenerator_gibbsState_eq_zero [Nonempty n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (hp : ∀ a, (p a).IsHermitian) :
    gaussianGenerator hQ p (gibbsState Q hQ) = 0 := by
  have h := gaussianGenerator_gibbs_intertwining hQ p hp 1
  simpa only [mul_one, gaussianHeisenberg_one, mul_zero, zero_mul,
    gibbsSqrt_mul_self] using h

end TFIMCKG
