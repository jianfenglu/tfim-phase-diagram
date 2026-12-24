module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Factorial threshold for the rod load

Appendix J.2.4, p. 121, L4914. The term of order `r` in the series for
`exp (A*k)` bounds `A^r / r!` after division by `k^r`. This gives
the desired exponential saving for every integer `k > 1`.
-/

public section
namespace TFIMCKG
open Filter

/-- A load threshold of order `k / log k` absorbs both the four prescribed
occupants and an exponential multiplicity factor, with any fixed decay rate. -/
theorem exists_factorial_threshold {A B c : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∃ r : ℕ, 1 ≤ r ∧
      (4 : ℝ) + r ≤ C * k / Real.log k ∧
      Real.exp (B * k) * (A^r / (r.factorial : ℝ)) ≤ Real.exp (-c * k) := by
  refine ⟨A + B + c + 5, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with k hk
  have hk₁ : (1 : ℝ) < k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := zero_lt_one.trans hk₁
  have hl := Real.log_pos hk₁
  let r := ⌈(A + B + c) * k / Real.log k⌉₊
  have hx : 0 < (A + B + c) * k / Real.log k := by positivity
  refine ⟨r, Nat.ceil_pos.mpr hx, ?_, ?_⟩
  · have h₅ : (5 : ℝ) ≤ 5 * k / Real.log k :=
      (le_div_iff₀ hl).mpr (mul_le_mul_of_nonneg_left (Real.log_le_self hk₀.le) (by norm_num))
    rw [add_mul, add_div]
    linarith only [Nat.ceil_lt_add_one hx.le, h₅]
  · have hr : (A + B + c) * k ≤ r * Real.log k :=
      (div_le_iff₀ hl).mp (Nat.le_ceil _)
    have hterm : A^r / (r.factorial : ℝ) ≤ Real.exp (A * k - r * Real.log k) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hk₀, le_div_iff₀ (by positivity),
        div_mul_eq_mul_div, ← mul_pow]
      exact Real.pow_div_factorial_le_exp _ (mul_pos hA hk₀).le r
    refine (mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hr]

end TFIMCKG
