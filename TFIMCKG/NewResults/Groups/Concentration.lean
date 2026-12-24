module

public import TFIMCKG.NewResults.Groups.Classes
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Lower tails for fair thinning

Appendix J.3.4–5, p. 125, L5026 and L5034. Only the coins in a fixed
neighbor set enter the generating function. Evaluating it at `exp (-1)`
gives a bound on the probability of retaining too few neighbors.
-/

public section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V : Type} {W N : Finset V}

/-- The generating function of the number retained in a fixed subset of `W`. -/
theorem fairSubsets_pow_card_inter (hN : N ⊆ W) (z : ℝ) :
    fairSubsets (fun T => z ^ (N ∩ T).card) W = ((1 + z) / 2) ^ N.card := by
  have h := fairSubsets_filter_mul W (· ∈ N) (fun T => z ^ T.card) (fun _ => 1)
  simp only [filter_mem_eq_inter, inter_eq_right.mpr hN, fairSubsets_one, mul_one] at h
  have hs := prod_one_add (f := fun _ : V => z) N
  simp only [prod_const] at hs
  simp_rw [inter_comm N]
  rw [h, fairSubsets, ← hs, div_pow]

private theorem fair_coin_exp_le :
    (1 + Real.exp (-1)) / 2 ≤ Real.exp (-(3 / 10)) := by
  have he : Real.exp (-1) ≤ 2 / 5 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [Real.quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]
  linarith only [he, Real.add_one_le_exp (-(3 / 10))]

/-- An exponential lower-tail bound with an arbitrary real threshold. -/
theorem fairSubsets_inter_lower_tail (hN : N ⊆ W) (a : ℝ) :
    fairSubsets (fun T => if ((N ∩ T).card : ℝ) < a then 1 else 0) W ≤
      Real.exp (a - 3 / 10 * N.card) := by
  calc
    _ ≤ Real.exp a * fairSubsets (fun T => Real.exp (-1) ^ (N ∩ T).card) W := by
      unfold fairSubsets
      rw [← mul_div_assoc, mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun T _ => ?_) (by positivity)
      rw [← Real.exp_nat_mul, ← Real.exp_add, mul_neg_one]
      split
      · next h => exact Real.one_le_exp (by linarith only [h])
      · exact (Real.exp_pos _).le
    _ = Real.exp a * ((1 + Real.exp (-1)) / 2) ^ N.card := by
      rw [fairSubsets_pow_card_inter hN]
    _ ≤ Real.exp a * Real.exp (-(3 / 10)) ^ N.card :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) fair_coin_exp_le _)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, mul_neg, mul_comm (N.card : ℝ), sub_eq_add_neg]

/-- A degree lower bound `d` suffices for the threshold `d / 4`. -/
theorem fairSubsets_quarter_le {d : ℝ} (hN : N ⊆ W) (hd : d ≤ (N.card : ℝ)) :
    fairSubsets (fun T => if ((N ∩ T).card : ℝ) < d / 4 then 1 else 0) W ≤
      Real.exp (-(1 / 20) * d) := by
  refine (fairSubsets_inter_lower_tail hN _).trans (Real.exp_le_exp.mpr ?_)
  linarith only [hd]

end TFIMCKG
