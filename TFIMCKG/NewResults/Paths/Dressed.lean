module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TFIMCKG.NewResults.Erasure.Flow

/-! A uniform one-step estimate for the marked product in Appendix L.3.1,
pp. 161–162, L5901. The cost of conjugating the first-order remainder
affects only how fine the mesh must be at fixed volume. -/

public section
namespace TFIMCKG

open Asymptotics Filter NormedSpace
open scoped Topology Matrix.Norms.L2Operator

variable {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]

private theorem dressedStep_conjugate_norm_le (Q X : Matrix n n ℂ) {s t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) s) :
    ‖exp (t • Q) * X * exp ((-t) • Q)‖ ≤ Real.exp (s * ‖Q‖) ^ 2 * ‖X‖ := by
  have hf := cut_flow_norm_le 0 Q (M := ‖Q‖) ht.1 (by simp)
  simp only [smul_zero, exp_zero, zero_sub, smul_neg, ← neg_smul, neg_neg, one_mul, mul_one] at hf
  have hm : Real.exp (‖Q‖ * t) ≤ Real.exp (s * ‖Q‖) := by
    rw [Real.exp_le_exp, mul_comm]
    exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
  rw [sq, mul_right_comm]
  exact norm_mul_le_of_le (norm_mul_le_of_le (hf.1.trans hm) le_rfl) (hf.2.trans hm)

private theorem dressedStep_term_le (Q X Y A : Matrix n n ℂ) {s h t : ℝ}
    (hh : 0 ≤ h) (ht : t ∈ Set.Icc (0 : ℝ) s) (hc : Commute Q Y) :
    ‖exp (t • Q) * X * exp ((-(t - h)) • Q)‖ ≤
      ‖Y‖ + h * ‖exp (t • Q) * A * exp ((-t) • Q)‖ +
        Real.exp (s * ‖Q‖) ^ 2 * ‖X * exp (h • Q) - Y - h • A‖ := by
  let R := X * exp (h • Q) - Y - h • A
  have hs : exp ((-(t - h)) • Q) = exp (h • Q) * exp ((-t) • Q) := by
    rw [neg_sub, sub_eq_add_neg, add_smul,
      Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left h).smul_right (-t))]
  have hy : exp (t • Q) * Y * exp ((-t) • Q) = Y := by
    rw [(hc.smul_left t).exp_left.eq, mul_assoc, neg_smul,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • Q)).neg_right,
      add_neg_cancel, exp_zero, mul_one]
  have hR : X * exp (h • Q) = Y + h • A + R := by
    dsimp only [R]
    abel
  conv_lhs =>
    rw [hs, ← mul_assoc, mul_assoc (exp (t • Q)) X, hR, mul_add, mul_add,
      add_mul, add_mul, hy, Matrix.mul_smul, Matrix.smul_mul]
  refine norm_add₃_le.trans (add_le_add ?_ (dressedStep_conjugate_norm_le Q R ht))
  rw [norm_smul, Real.norm_of_nonneg hh]

/-- A commuting initial family and a uniform bound on its dressed derivatives
control the sum of the step norms simultaneously for all times in the segment. -/
theorem dressedStep_eventually (Q : Matrix n n ℂ) (F : ℝ → α → Matrix n n ℂ)
    (A : α → Matrix n n ℂ) {s C : ℝ} (hs : 0 ≤ s)
    (h0 : ∑ a, ‖F 0 a‖ ≤ 1) (hcomm : ∀ a, Commute Q (F 0 a))
    (hd : ∀ a, HasDerivAt (fun h => F h a * exp (h • Q)) (A a) 0)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) s, ∑ a, ‖exp (t • Q) * A a * exp ((-t) • Q)‖ ≤ C) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) s,
      (∑ a, ‖exp (t • Q) * F h a * exp ((-(t - h)) • Q)‖) ≤ Real.exp ((C + 1) * h) := by
  let R (a : α) (h : ℝ) := F h a * exp (h • Q) - F 0 a - h • A a
  have ho : (∑ a, fun h => ‖R a h‖) =o[𝓝 (0 : ℝ)] (fun h => h) := by
    apply IsLittleO.sum
    intro a _
    apply IsLittleO.norm_left
    simpa only [R, zero_smul, exp_zero, mul_one, sub_zero] using (hd a).isLittleO
  let B := Real.exp ‖s • Q‖ ^ 2
  filter_upwards [((ho.const_mul_left B).eventuallyLE.filter_mono nhdsWithin_le_nhds),
    self_mem_nhdsWithin] with h hR hh
  change 0 < h at hh
  rw [Finset.sum_apply, Real.norm_of_nonneg hh.le, Real.norm_eq_abs] at hR
  have hr : Real.exp (s * ‖Q‖) ^ 2 * (∑ a, ‖R a h‖) ≤ h := by
    simpa only [B, norm_smul, Real.norm_of_nonneg hs] using (le_abs_self _).trans hR
  intro t ht
  refine (Finset.sum_le_sum fun a _ => dressedStep_term_le Q (F h a) (F 0 a) (A a)
    hh.le ht (hcomm a)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left (hA t ht) hh.le)) hr).trans ?_
  exact le_trans (le_of_eq (by ring)) (Real.add_one_le_exp _)

end TFIMCKG
