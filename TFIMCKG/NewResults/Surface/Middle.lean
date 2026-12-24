module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A moment at an intermediate scale

Appendix J.4.3, p. 128, L5122–5127. A normalized nonnegative measure
with small second moment about one and bounded moment of order twice
the target gives a small error at the target. No upper support bound
is assumed. We use the squared form of (J.23).
-/

public section
namespace TFIMCKG
open Finset

theorem pow_sub_one_sq_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (x^m - 1)^2 ≤ (x - 1)^2 * ((m:ℝ)^2 * (1 + x^(2*m))) := by
  have hb := abs_pow_sub_pow_le x 1 m
  rw [one_pow,abs_of_nonneg hx,abs_one] at hb
  have hc : (max x 1 ^ (m - 1))^2 ≤ 1 + x^(2*m) := by
    rcases le_total x 1 with h|h
    · rw [max_eq_right h,one_pow,one_pow]
      exact le_add_of_nonneg_right (by positivity)
    rw [max_eq_left h,← pow_mul]
    exact (pow_le_pow_right₀ h (by omega : (m-1)*2 ≤ 2*m)).trans
      (le_add_of_nonneg_left zero_le_one)
  have he := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow,mul_pow,sq_abs,mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (sq_nonneg _)) (sq_nonneg _))

theorem weighted_middle_moment {X : Type*} [Fintype X] {μ x : X → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hx : ∀ i, 0 ≤ x i) (h₁ : (∑ i, μ i) = 1) (m : ℕ) :
    ((∑ i, μ i * x i ^ m) - 1)^2 ≤
      ((∑ i, μ i * x i ^ 2) - 2 * ∑ i, μ i * x i + 1) *
      ((m:ℝ)^2 * (1 + ∑ i, μ i * x i ^ (2*m))) := by
  have h : (∑ i, μ i * (x i ^ m - 1))^2 ≤
      (∑ i, μ i * (x i - 1)^2) *
      (∑ i, μ i * ((m:ℝ)^2 * (1 + x i ^ (2*m)))) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => mul_nonneg (hμ i) (sq_nonneg _))
      (fun i _ => mul_nonneg (hμ i) (mul_nonneg (sq_nonneg _)
        (add_nonneg zero_le_one (pow_nonneg (hx i) _)))) ?_
    intro i _
    rw [mul_pow,mul_mul_mul_comm,← sq]
    exact mul_le_mul_of_nonneg_left (pow_sub_one_sq_le (hx i) m) (sq_nonneg _)
  have he (i : X) : μ i * (x i-1)^2 = μ i * x i ^ 2 - 2 * (μ i*x i) + μ i := by ring
  simp only [he,mul_sub,mul_one,sum_sub_distrib,h₁,sum_add_distrib,← mul_sum,
    mul_left_comm (μ _) ((m:ℝ)^2),mul_add] at h
  rw [← sum_mul,h₁,one_mul] at h
  exact h.trans_eq (by ring)

/-- A flat first step and a small second moment rule out the prescribed rise.
The tolerance is chosen independently of the size of the state space. -/
theorem middle_moment_obstruction {X : Type*} [Fintype X] {μ x : X → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hx : ∀ i, 0 ≤ x i) (h₁ : (∑ i, μ i) = 1)
    {m : ℕ} {q η C : ℝ} (hq : 0 ≤ q) (hη : 4*q ≤ η)
    (ht : 5*q * ((m:ℝ)^2 * (1+C)) < (η/2)^2)
    (ha : 1-2*q ≤ ∑ i, μ i*x i) (hb : (∑ i, μ i*x i^2) ≤ 1+q)
    (hd : (∑ i, μ i*x i^(2*m)) ≤ C) (hr : 1+η-2*q ≤ ∑ i, μ i*x i^m) :
    False := by
  have hm := weighted_middle_moment hμ hx h₁ m
  apply ht.not_ge
  refine (pow_le_pow_left₀ (by linarith only [hη,hq] : 0 ≤ η/2)
    (by linarith only [hr,hη] : η/2 ≤ (∑ i, μ i*x i^m) - 1) 2).trans (hm.trans ?_)
  have he := sum_nonneg (s := univ) (fun i _ => mul_nonneg (hμ i) (pow_nonneg (hx i) (2*m)))
  exact mul_le_mul (by linarith only [ha,hb])
    (mul_le_mul_of_nonneg_left (add_le_add_right hd _) (sq_nonneg _))
    (by positivity) (by positivity)

open Filter Topology

theorem exists_middle_moment_scale (B : ℕ) {η : ℝ} (hη : 0 < η) (C : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ 4 * (1/3:ℝ)^k ≤ η ∧
      5 * (1/3:ℝ)^k * (((3*B*k : ℕ) : ℝ)^2 * (1+C)) < (η/2)^2 := by
  have h₀ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)).const_mul 4)
  have h₂ := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)).const_mul (5 * (3*(B:ℝ))^2 * (1+C))
  rw [mul_zero] at h₀ h₂
  have ht := h₂.eventually (gt_mem_nhds (by positivity : 0 < (η/2)^2))
  obtain ⟨k,hk,hk',he⟩ :=
    ((eventually_ge_atTop 1).and ((h₀.eventually (ge_mem_nhds hη)).and ht)).exists
  refine ⟨k,hk,hk',?_⟩
  push_cast
  exact lt_of_eq_of_lt (by ring) he

end TFIMCKG
