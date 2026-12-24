module

public import TFIMCKG.GaussianLinearity
public import TFIMCKG.ScalarKMS

/-! Separate the integrated anticommutator from the Gaussian gain. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem integral_gaussian_anticommutator {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S A : Matrix n n ℂ) :
    let W := ∫ z : ℝ, gaussianWeight z •
      ((gaussianJump Q S z)ᴴ * gaussianJump Q S z)
    (∫ z : ℝ, gaussianWeight z •
      (((gaussianJump Q S z)ᴴ * gaussianJump Q S z) * A +
       A * ((gaussianJump Q S z)ᴴ * gaussianJump Q S z))) = W*A + A*W := by
  let F (z : ℝ) := gaussianWeight z • ((gaussianJump Q S z)ᴴ * gaussianJump Q S z)
  have hf :=
    integrable_weighted_gaussianJump hQ S (fun J => Jᴴ * J) (by fun_prop)
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    ((LinearMap.mulLeftRight ℝ (1,A)) + (LinearMap.mulLeftRight ℝ (A,1))).toContinuousLinearMap
  have hL (X : Matrix n n ℂ) : L X = X*A + A*X := by
    change 1*X*A + A*X*1 = _
    simp
  change _ = (∫ z : ℝ, F z)*A + A*(∫ z : ℝ, F z)
  rw [← hL (∫ z : ℝ, F z)]
  have hcomm : (∫ z : ℝ, L (F z)) = L (∫ z : ℝ, F z) :=
    L.integral_comp_comm (φ := F) hf
  rw [← hcomm]
  apply integral_congr_ae
  filter_upwards with z
  rw [hL]
  dsimp only [F]
  simp only [smul_add, Matrix.smul_mul, Matrix.mul_smul]

theorem integral_gaussian_dissipation_split {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S A : Matrix n n ℂ) (gain : Matrix n n ℂ → Matrix n n ℂ) (hg : Continuous gain) :
    let W := ∫ z : ℝ, gaussianWeight z •
      ((gaussianJump Q S z)ᴴ * gaussianJump Q S z)
    (∫ z : ℝ, let J := gaussianJump Q S z
      gaussianWeight z • (gain J - (1/2 : ℂ) • ((Jᴴ*J)*A + A*(Jᴴ*J)))) =
      (∫ z : ℝ, gaussianWeight z • gain (gaussianJump Q S z)) -
      (1/2 : ℂ) • (W*A + A*W) := by
  have hgi := integrable_weighted_gaussianJump hQ S gain hg
  have hli := integrable_weighted_gaussianJump hQ S
    (fun J => (1/2 : ℂ) • ((Jᴴ*J)*A + A*(Jᴴ*J))) (by fun_prop)
  dsimp only
  simp_rw [smul_sub]
  rw [integral_sub hgi hli]
  simp_rw [smul_comm (gaussianWeight _) (1/2 : ℂ)]
  rw [integral_smul, integral_gaussian_anticommutator hQ S A]

end TFIMCKG
