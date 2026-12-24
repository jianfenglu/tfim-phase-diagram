module

public import TFIMCKG.NewResults.Queries.Budget
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite rounds of contraction with a fixed prefactor

For the dual estimate on p. 160 each step replaces one exponential
by another and adds a fixed error. The exponent decreases geometrically.
The prefactor also covers the empty record and is paid only once.
-/

public section
namespace TFIMCKG
open Real

variable {C a θ ε η D : ℝ} {r w : ℕ} {V : ℕ → ℝ}

private theorem query_rounds (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hcrude : ∀ j, r ≤ j → j ≤ 2*r → V j ≤ exp (C + 16*C*r))
    (hstep : ∀ j, r ≤ j → j+w ≤ 2*r → ∀ u E : ℝ, 0 ≤ E →
      V (j+w) ≤ exp (C+u) + E → V j ≤ exp (C+(1-θ)*u+16*ε*r) + E + D)
    (k j : ℕ) (hj : r ≤ j) (hfit : j+k*w ≤ 2*r) :
    V j ≤ exp (C+((1-θ)^k*(16*C) + k*(16*ε))*r) + k*D := by
  induction k generalizing j with
  | zero =>
    simpa using hcrude j hj (by simpa using hfit)
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm] at hfit
    have hnext := ih (j+w) (by omega) hfit
    have hs := hstep j hj (by omega) _ _ (mul_nonneg (Nat.cast_nonneg k) hD) hnext
    rw [Nat.cast_succ, add_mul _ 1 D, one_mul, ← add_assoc]
    refine hs.trans (add_le_add_left (add_le_add_left (exp_le_exp.mpr ?_) _) _)
    rw [pow_succ]
    have h : 0 ≤ θ * k * (16*ε) * r := by positivity
    linarith only [h]

/-- Choose the available exponent and number of rounds before the width or
the radius. The error has no fractional power. -/
theorem query_round_parameters (hC : 0 < C) (ha : 0 < a) (hη : 0 < η) :
    ∃ θ ε : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ*C ≤ a ∧ 0 < ε ∧ ∃ k : ℕ,
    ∀ w r : ℕ, k*w ≤ r → ∀ (V : ℕ → ℝ) (D : ℝ), 0 ≤ D →
      (∀ j, r ≤ j → j ≤ 2*r → V j ≤ exp (C + 16*C*r)) →
      (∀ j, r ≤ j → j+w ≤ 2*r → ∀ u E : ℝ, 0 ≤ E →
        V (j+w) ≤ exp (C+u) + E → V j ≤ exp (C+(1-θ)*u+16*ε*r) + E + D) →
      V r ≤ exp (C + η*r) + k*D := by
  let θ := min 1 (a/C)
  have hθ : 0 < θ := lt_min zero_lt_one (by positivity)
  have hθ' : θ ≤ 1 := min_le_left _ _
  have hc : θ*C ≤ a := (le_div_iff₀ hC).mp (min_le_right _ _)
  have h16 : 0 < 16*C := by positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (η/2)/(16*C))
    (sub_lt_self 1 hθ)
  let ε := η / (32 * (k+1 : ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  have he : (1-θ)^k*(16*C) + k*(16*ε) ≤ η := by
    have hz : ε * (32 * (k+1 : ℝ)) = η := div_mul_cancel₀ _ (by positivity)
    linarith only [(lt_div_iff₀ h16).mp hk,hz,hε]
  refine ⟨θ,ε,hθ.le,hθ',hc,hε,k,?_⟩
  intro w r hfit V D hD hcrude hstep
  refine (query_rounds hθ.le hε.le hD hcrude hstep k r le_rfl (by omega)).trans ?_
  exact add_le_add_left (exp_le_exp.mpr (add_le_add_right
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg r)) C)) _

end TFIMCKG
