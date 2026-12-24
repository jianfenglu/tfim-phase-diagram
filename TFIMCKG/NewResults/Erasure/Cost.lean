module

public import TFIMCKG.NewResults.Erasure.Weight
public import TFIMCKG.NewResults.Interpolation.Family

/-! Comparing normalized short Gibbs roots across a cut (L5792).
Their unit Schatten norms control the ratio of normalizing factors. -/

public section
namespace TFIMCKG
open NormedSpace
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator ContinuousFunctionalCalculus

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem transfer_scale_le {m : ℕ} (hm : 0 < m) (X Y T A B : Matrix n n ℂ)
    (hx : schattenEven m X = 1) (hy : schattenEven m Y = 1)
    (ht : X*T = 1) (hab : A*B = 1) (z : ℂ) (hz : T*Y = z • A) :
    ‖T*Y‖ ≤ ‖B‖ * ‖A‖ := by
  have he : Y*B = z • X := by
    calc
      _ = X * (T*Y) * B := by rw [← mul_assoc, ht, one_mul]
      _ = _ := by rw [hz, Matrix.mul_smul, Matrix.smul_mul, mul_assoc, hab, mul_one]
  have h := schattenEven_mul_right_le hm Y B
  rw [he, schattenEven_smul hm, hx, hy, one_mul, mul_one] at h
  rw [hz, norm_smul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

variable [Nonempty n]

theorem gibbsDensity_rpow_exp (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (s : ℝ) :
    (gibbsDensity Q hQ).matrix ^ s =
      Real.exp (-s * Real.log (partitionFunction Q)) • exp ((-s) • Q) := by
  rw [← shortRoot_exp_log, regionalExpo, Complex.coe_smul]
  change exp (s • matrixLog (gibbsState Q hQ) _) = _
  rw [matrixLog_gibbsState]
  let t := -s * Real.log (partitionFunction Q)
  have he : exp (algebraMap ℝ (Matrix n n ℂ) t) = Real.exp t • (1 : Matrix n n ℂ) := by
    rw [Real.exp_eq_exp_ℝ, ← Algebra.algebraMap_eq_smul_one, algebraMap_exp_comm]
  have hl : s • (-Q - Real.log (partitionFunction Q) • (1 : Matrix n n ℂ)) =
      algebraMap ℝ (Matrix n n ℂ) t + (-s) • Q := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, smul_neg]
    simp only [t, neg_mul, neg_smul]
    abel
  rw [hl, Matrix.exp_add_of_commute _ _ (Algebra.commutes t ((-s) • Q)), he,
    Matrix.smul_mul, one_mul]

/-- No estimate on the absolute partition function is needed.
One unnormalized transfer in each direction suffices. -/
theorem gibbsDensity_rpow_compare {m : ℕ} (hm : 0 < m)
    (Q H : Matrix n n ℂ) (hQ : Q.IsHermitian) (hH : H.IsHermitian) :
    let s := (2 * (m : ℝ))⁻¹
    ‖(gibbsDensity Q hQ).matrix ^ (-s) * (gibbsDensity H hH).matrix ^ s‖ ≤
      ‖exp (s • H) * exp ((-s) • Q)‖ * ‖exp (s • Q) * exp ((-s) • H)‖ := by
  intro s
  obtain ⟨_, _, hx, ht⟩ := schattenEven_faithful_root hm (gibbsDensity Q hQ)
  obtain ⟨_, _, hy, _⟩ := schattenEven_faithful_root hm (gibbsDensity H hH)
  refine transfer_scale_le hm _ _ _ _ _ hx hy ht ?_
    ((Real.exp (- -s * Real.log (partitionFunction Q)) *
      Real.exp (-s * Real.log (partitionFunction H)) : ℝ) : ℂ) ?_
  · have hcancel (M : Matrix n n ℂ) : exp ((-s) • M) * exp (s • M) = 1 := by
      rw [neg_smul, ← Matrix.exp_add_of_commute _ _ (Commute.refl (s • M)).neg_left,
        neg_add_cancel, exp_zero]
    rw [mul_assoc, ← mul_assoc (exp ((-s) • H)), hcancel, one_mul,
      neg_smul, ← Matrix.exp_add_of_commute _ _ (Commute.refl (s • Q)).neg_right,
      add_neg_cancel, exp_zero]
  · rw [gibbsDensity_rpow_exp, gibbsDensity_rpow_exp, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.coe_smul, neg_neg]

end TFIMCKG
