module

public import TFIMCKG.NewResults.Groups.Retain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Many pairs retained with an even total

Appendix J.3.5, p. 125, L5034. We first count pairs with both members
retained, leaving promotion for a separate step. The first moment uses
only the two endpoints of each pair, so distinct pairs may overlap.
-/

public section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {M : Finset (V × V)}

/-- Expected number of retained pairs, counting zero on odd totals. -/
theorem fairSubsets_even_retainedPairs_card (hV : 3 ≤ Fintype.card V)
    (hne : ∀ e ∈ M, e.1 ≠ e.2) :
    fairSubsets (fun T => if Even T.card then ((retainedPairs M T).card : ℝ) else 0) univ =
      (M.card : ℝ) / 8 := by
  calc
    _ = ∑ e ∈ M, fairSubsets (fun T =>
        if Even T.card ∧ e.1 ∈ T ∧ e.2 ∈ T then 1 else 0) univ := by
      unfold fairSubsets
      rw [← sum_div, sum_comm]
      refine congrArg (· / _) (sum_congr rfl fun T _ => ?_)
      by_cases h : Even T.card
      · simp only [h, true_and, ↓reduceIte, sum_boole, retainedPairs]
      · simp only [h, false_and, ↓reduceIte, sum_const_zero]
    _ = ∑ _e ∈ M, (1 / 8 : ℝ) :=
      sum_congr rfl fun e he => fairSubsets_even_pair hV (hne e he)
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

/-- With probability at least one sixteenth, the total is even and at
least one eighth of the original pairs survive thinning. -/
theorem fairSubsets_even_retainedPairs_ge (hV : 3 ≤ Fintype.card V)
    (hne : ∀ e ∈ M, e.1 ≠ e.2) :
    (1 / 16 : ℝ) ≤ fairSubsets (fun T => if Even T.card ∧
      (M.card : ℝ) / 8 ≤ ((retainedPairs M T).card : ℝ) then 1 else 0) univ := by
  by_cases hM : M = ∅
  · subst M
    simp only [retainedPairs, filter_empty, card_empty, Nat.cast_zero, zero_div, le_refl,
      and_true, fairSubsets_even_card hV]
    norm_num
  have hm : 0 < (M.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hM))
  have hb :
      fairSubsets (fun T => if Even T.card then ((retainedPairs M T).card : ℝ) else 0) univ ≤
        (M.card : ℝ) / 8 * fairSubsets (fun T : Finset V => if Even T.card then 1 else 0) univ +
        (M.card : ℝ) * fairSubsets (fun T => if Even T.card ∧
          (M.card : ℝ) / 8 ≤ ((retainedPairs M T).card : ℝ) then 1 else 0) univ := by
    unfold fairSubsets
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun T _ => ?_) (by positivity)
    by_cases he : Even T.card
    · simp only [he, true_and, ↓reduceIte, mul_one]
      split
      · rw [mul_one]
        exact (Nat.cast_le.mpr (card_le_card retainedPairs_subset)).trans
          (le_add_of_nonneg_left (by positivity))
      · next h => simpa only [mul_zero, add_zero] using (le_of_not_ge h)
    · simp only [he, false_and, ↓reduceIte, mul_zero, add_zero, le_refl]
  rw [fairSubsets_even_retainedPairs_card hV hne, fairSubsets_even_card hV] at hb
  apply le_of_mul_le_mul_left _ hm
  linarith only [hb]

end TFIMCKG
