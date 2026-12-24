module

public import TFIMCKG.GaussianHeisenberg
public import Mathlib.Tactic.Module

/-! Exact carré du champ of the observable generator. The coherent correction
drops out by the Leibniz rule; no detailed balance or stationarity is needed. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator

variable {n : Type*} [Fintype n]

/-- For one jump, the observable Leibniz defect is its commutator square. -/
theorem heisenbergJumpDissipator_carre (J A : Matrix n n ℂ) :
    heisenbergJumpDissipator J (Aᴴ * A) -
      heisenbergJumpDissipator J Aᴴ * A - Aᴴ * heisenbergJumpDissipator J A =
    (J * A - A * J)ᴴ * (J * A - A * J) := by
  simp only [heisenbergJumpDissipator, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    add_mul, mul_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, mul_assoc, smul_add]
  module

private theorem coherent_carre (H A : Matrix n n ℂ) :
    Complex.I • (H * (Aᴴ * A) - (Aᴴ * A) * H) -
      (Complex.I • (H * Aᴴ - Aᴴ * H)) * A -
      Aᴴ * (Complex.I • (H * A - A * H)) = 0 := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_assoc, smul_sub]
  abel

variable [DecidableEq n]

private def freqD {Q : Matrix n n ℂ} (S A : Matrix n n ℂ) (z : ℝ) : Matrix n n ℂ :=
  gaussianWeight z • heisenbergJumpDissipator (gaussianJump Q S z) A

private theorem freqD_integral_mul_right {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S A B : Matrix n n ℂ) :
    (∫ z : ℝ, freqD (Q := Q) S A z) * B = ∫ z : ℝ, freqD (Q := Q) S A z * B := by
  let r := (LinearMap.mulRight ℂ B).toContinuousLinearMap
  change r (∫ z : ℝ, freqD (Q := Q) S A z) = ∫ z : ℝ, r (freqD (Q := Q) S A z)
  symm
  apply r.integral_comp_comm
  exact integrable_weighted_gaussianJump hQ S (fun J => heisenbergJumpDissipator J A)
    (by unfold heisenbergJumpDissipator; fun_prop)

private theorem mul_left_freqD_integral {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S A B : Matrix n n ℂ) :
    B * (∫ z : ℝ, freqD (Q := Q) S A z) = ∫ z : ℝ, B * freqD (Q := Q) S A z := by
  let l := (LinearMap.mulLeft ℂ B).toContinuousLinearMap
  change l (∫ z : ℝ, freqD (Q := Q) S A z) = ∫ z : ℝ, l (freqD (Q := Q) S A z)
  symm
  apply l.integral_comp_comm
  exact integrable_weighted_gaussianJump hQ S (fun J => heisenbergJumpDissipator J A)
    (by unfold heisenbergJumpDissipator; fun_prop)

private theorem freqD_integral_carre {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S A : Matrix n n ℂ) :
    (∫ z : ℝ, freqD (Q := Q) S (Aᴴ * A) z) -
      (∫ z : ℝ, freqD (Q := Q) S Aᴴ z) * A - Aᴴ * (∫ z : ℝ, freqD (Q := Q) S A z) =
    ∫ z : ℝ, let J := gaussianJump Q S z; gaussianWeight z • ((J * A - A * J)ᴴ * (J * A - A * J)) := by
  have h₁ := integrable_weighted_gaussianJump hQ S (fun J => heisenbergJumpDissipator J (Aᴴ * A))
    (by unfold heisenbergJumpDissipator; fun_prop)
  have h₂ := integrable_weighted_gaussianJump hQ S (fun J => heisenbergJumpDissipator J Aᴴ * A)
    (by unfold heisenbergJumpDissipator; fun_prop)
  have h₃ := integrable_weighted_gaussianJump hQ S (fun J => Aᴴ * heisenbergJumpDissipator J A)
    (by unfold heisenbergJumpDissipator; fun_prop)
  rw [freqD_integral_mul_right hQ, mul_left_freqD_integral hQ]
  simp only [freqD, Matrix.smul_mul, Matrix.mul_smul]
  rw [← integral_sub h₁ h₂]
  erw [← integral_sub (h₁.sub h₂) h₃]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply, ← smul_sub, heisenbergJumpDissipator_carre]

/-- The exact Gaussian CKG observable Leibniz defect is the integral of the
positive commutator square, without imposing stationarity on a state. -/
theorem gaussianHeisenberg_carre {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (proposals : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    gaussianHeisenberg hQ proposals (Aᴴ * A) -
      gaussianHeisenberg hQ proposals Aᴴ * A - Aᴴ * gaussianHeisenberg hQ proposals A =
    ∑ a : ι, ∫ z : ℝ, let J := gaussianJump Q (proposals a) z
      gaussianWeight z • ((J * A - A * J)ᴴ * (J * A - A * J)) := by
  let C (B : Matrix n n ℂ) :=
    Complex.I • (gaussianCoherent hQ proposals * B - B * gaussianCoherent hQ proposals)
  let F (a : ι) (B : Matrix n n ℂ) := ∫ z : ℝ, freqD (Q := Q) (proposals a) B z
  change (C (Aᴴ * A) + ∑ a, F a (Aᴴ * A)) -
      (C Aᴴ + ∑ a, F a Aᴴ) * A - Aᴴ * (C A + ∑ a, F a A) = _
  calc
    _ = (C (Aᴴ * A) - C Aᴴ * A - Aᴴ * C A) +
        (∑ a, (F a (Aᴴ * A) - F a Aᴴ * A - Aᴴ * F a A)) := by
      simp only [add_mul, mul_add, Matrix.sum_mul, Matrix.mul_sum, Finset.sum_sub_distrib]
      abel
    _ = _ := by
      have hC : C (Aᴴ * A) - C Aᴴ * A - Aᴴ * C A = 0 := coherent_carre _ _
      rw [hC, zero_add]
      apply Finset.sum_congr rfl
      intro a _
      exact freqD_integral_carre hQ (proposals a) A

end TFIMCKG
