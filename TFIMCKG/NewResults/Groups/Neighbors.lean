module

public import TFIMCKG.NewResults.Groups.Concentration

/-!
# Simultaneous lower bounds for retained neighbors

Appendix J.3.4–5, p. 125, L5026 and L5034. The neighbor sets may overlap.
The same estimate applies to common neighbors in an assigned class and
cross-neighbors of non-low vertices. The original event can depend on
all the thinning coins.
-/

public section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V I : Type} {W : Finset V} {S : Finset I} {N : I → Finset V} {d : ℝ}

/-- Union bound for a finite family of events under fair thinning. -/
theorem fairSubsets_exists_le (W : Finset V) (S : Finset I) (A : I → Finset V → Prop) :
    fairSubsets (fun T => if ∃ i ∈ S, A i T then 1 else 0) W ≤
      ∑ i ∈ S, fairSubsets (fun T => if A i T then 1 else 0) W := by
  unfold fairSubsets
  rw [← sum_div, sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun T _ => ?_) (by positivity)
  rw [sum_boole]
  split
  · next h => exact_mod_cast one_le_card.mpr (filter_nonempty_iff.mpr h)
  · exact Nat.cast_nonneg _

/-- The chance of any neighborhood missing its threshold is exponentially
small in the uniform lower bound on the original neighborhood sizes. -/
theorem fairSubsets_bad_le (hN : ∀ i ∈ S, N i ⊆ W) (hd : ∀ i ∈ S, d ≤ ((N i).card : ℝ)) :
    fairSubsets (fun T => if ∃ i ∈ S, ((N i ∩ T).card : ℝ) < d / 4 then 1 else 0) W ≤
      (S.card : ℝ) * Real.exp (-(1 / 20) * d) := by
  refine (fairSubsets_exists_le W S (fun i T => ((N i ∩ T).card : ℝ) < d / 4)).trans ?_
  refine (sum_le_sum fun i hi => fairSubsets_quarter_le (hN i hi) (hd i hi)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]

/-- Intersecting any thinning event with all the neighborhood requirements
costs at most the unconditional failure probability bound. -/
theorem fairSubsets_good_ge (P : Finset V → Prop)
    (hN : ∀ i ∈ S, N i ⊆ W) (hd : ∀ i ∈ S, d ≤ ((N i).card : ℝ)) :
    fairSubsets (fun T => if P T then 1 else 0) W -
        (S.card : ℝ) * Real.exp (-(1 / 20) * d) ≤
      fairSubsets (fun T => if P T ∧ ∀ i ∈ S, d / 4 ≤ ((N i ∩ T).card : ℝ)
        then 1 else 0) W := by
  refine (sub_le_sub_left (fairSubsets_bad_le hN hd) _).trans ?_
  unfold fairSubsets
  rw [← sub_div, ← sum_sub_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun T _ => ?_) (by positivity)
  by_cases h : ∃ i ∈ S, ((N i ∩ T).card : ℝ) < d / 4
  · rw [ite_eq_left h]
    split_ifs <;> norm_num
  · have hg : ∀ i ∈ S, d / 4 ≤ ((N i ∩ T).card : ℝ) :=
      fun i hi => le_of_not_gt fun ht => h ⟨i, hi, ht⟩
    rw [ite_eq_right h, sub_zero, if_congr (and_iff_left hg) rfl rfl]

end TFIMCKG
