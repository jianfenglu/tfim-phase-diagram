module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.Gronwall

/-! The short flow across a cut in Appendix L.2.3, p. 157, L5792. -/

public section
namespace TFIMCKG

open NormedSpace Set
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem cut_flow_bound (A B : Matrix n n ℂ) {M s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ t ∈ Icc 0 s, ‖exp (t • A) * (A - B) * exp ((-t) • B)‖ ≤
      M * ‖exp (t • A) * exp ((-t) • B)‖) :
    ‖exp (s • A) * exp ((-s) • B)‖ ≤ Real.exp (M * s) := by
  let f (t : ℝ) := exp (t • A) * exp ((-t) • B)
  let df (t : ℝ) := exp (t • A) * (A - B) * exp ((-t) • B)
  have hf (t : ℝ) : HasDerivAt f (df t) t := by
    simpa only [f, df, Pi.mul_def, neg_smul, smul_neg, mul_add, add_mul,
      neg_mul, mul_neg, mul_assoc, sub_eq_add_neg] using
      (hasDerivAt_exp_smul_const A t).mul (hasDerivAt_exp_smul_const' (-B) t)
  have h0 : ‖f 0‖ ≤ 1 := by
    simp only [f, neg_zero, zero_smul, exp_zero, one_mul]
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := f) (f' := df) (K := M) (ε := 0) (b := s)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).hasDerivWithinAt) h0
    (fun t ht => by rw [add_zero]; exact hd t (mem_Icc_of_Ico ht)) s (right_mem_Icc.mpr hs)
  rwa [sub_zero, gronwallBound_ε0, one_mul] at h

/-- One estimate for the omitted interaction conjugated by the full flow
controls both the cut flow and its inverse. -/
theorem cut_flow_norm_le (Q J : Matrix n n ℂ) {M s : ℝ} (hs : 0 ≤ s)
    (hJ : ∀ t ∈ Icc 0 s, ‖exp (t • Q) * J * exp ((-t) • Q)‖ ≤ M) :
    ‖exp (s • Q) * exp ((-s) • (Q - J))‖ ≤ Real.exp (M * s) ∧
    ‖exp (s • (Q - J)) * exp ((-s) • Q)‖ ≤ Real.exp (M * s) := by
  have cancel (t : ℝ) : exp ((-t) • Q) * exp (t • Q) = 1 := by
    let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
    rw [neg_smul, ← exp_add_of_commute (Commute.refl (t • Q)).neg_left, neg_add_cancel, exp_zero]
  constructor
  · apply cut_flow_bound Q (Q - J) hs
    intro t ht
    rw [sub_sub_cancel]
    have h := (norm_mul_le (exp (t • Q) * J * exp ((-t) • Q))
      (exp (t • Q) * exp ((-t) • (Q - J)))).trans
        (mul_le_mul_of_nonneg_right (hJ t ht) (norm_nonneg _))
    rwa [← mul_assoc (_ * _ * _) _ _, mul_assoc (_ * _) _ (exp (t • Q)), cancel, mul_one] at h
  · apply cut_flow_bound (Q - J) Q hs
    intro t ht
    rw [sub_sub_cancel_left, mul_neg, neg_mul, norm_neg, mul_comm M]
    have h := (norm_mul_le (exp (t • (Q - J)) * exp ((-t) • Q))
      (exp (t • Q) * J * exp ((-t) • Q))).trans
        (mul_le_mul_of_nonneg_left (hJ t ht) (norm_nonneg _))
    rwa [← mul_assoc (_ * _) (_ * _) _, ← mul_assoc (_ * _) _ _, mul_assoc _ _ (exp (t • Q)),
      cancel, mul_one] at h

end TFIMCKG
