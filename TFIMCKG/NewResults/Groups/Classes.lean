module

public import TFIMCKG.NewResults.Skeleton.Inverse

/-!
# Independent thinning in disjoint classes

Appendix J.3.4, p. 125, L5021–L5026. Restricting the retained vertices
to the remaining set costs one factor of 1/2 per removed vertex. On
the remaining set, averages of products over fibers factor exactly.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V : Type}

/-- Cost of removing the vertices outside `W`, for any observable of the retained set. -/
theorem fairSubsets_subset_univ [Fintype V] (W : Finset V) (g : Finset V → ℝ) :
    fairSubsets (fun T => if T ⊆ W then g T else 0) univ =
      (1 / 2 : ℝ) ^ (univ \ W).card * fairSubsets g W := by
  have hf : univ.powerset.filter (fun T => T ⊆ W) = W.powerset := by
    ext T
    simp only [mem_filter, mem_powerset, subset_univ, true_and]
  unfold fairSubsets
  rw [← sum_filter, hf, ← card_sdiff_add_card_eq_card (subset_univ W), pow_add,
    div_pow, one_pow, ← mul_div_mul_comm, one_mul]

/-- Split off one fair coin, preserving the entire retained subset. -/
theorem fairSubsets_insert {a : V} {W : Finset V} (ha : a ∉ W) (g : Finset V → ℝ) :
    fairSubsets g (insert a W) =
      (fairSubsets g W + fairSubsets (fun T => g (insert a T)) W) / 2 := by
  unfold fairSubsets
  rw [sum_powerset_insert ha, card_insert_of_notMem ha, pow_succ, ← add_div, div_div]

/-- The two restrictions of a fair subset to complementary parts are independent. -/
theorem fairSubsets_filter_mul (W : Finset V) (p : V → Prop) [DecidablePred p]
    (g h : Finset V → ℝ) :
    fairSubsets (fun T => g (T.filter p) * h (T.filter (fun v => ¬ p v))) W =
      fairSubsets g (W.filter p) * fairSubsets h (W.filter (fun v => ¬ p v)) := by
  induction W using Finset.induction_on generalizing g h with
  | empty => simp [fairSubsets]
  | @insert a W ha ih =>
    rw [fairSubsets_insert ha, ih]
    by_cases hp : p a
    · simp only [filter_insert, hp, not_true_eq_false, ↓reduceIte]
      rw [ih (fun T => g (insert a T)) h,
        fairSubsets_insert (notMem_mono (filter_subset p W) ha), ← add_mul, div_mul_eq_mul_div]
    · simp only [filter_insert, hp, not_false_eq_true, ↓reduceIte]
      rw [ih g (fun T => h (insert a T)),
        fairSubsets_insert (notMem_mono (filter_subset (fun v => ¬ p v) W) ha),
        ← mul_add, ← mul_div_assoc]

/-- Fair thinning factors over distinct fibers, even when the selected fibers do
not cover `W`. Each observable can depend on the full retained part of its fiber. -/
theorem fairSubsets_prod_fibers {I : Type*} (W : Finset V) (S : Finset I)
    (f : V → I) (g : I → Finset V → ℝ) :
    fairSubsets (fun T => ∏ u ∈ S, g u (T.filter (fun v => f v = u))) W =
      ∏ u ∈ S, fairSubsets (g u) (W.filter (fun v => f v = u)) := by
  induction S using Finset.induction_on generalizing W with
  | empty => simp only [prod_empty, fairSubsets_one]
  | @insert a S ha ih =>
    have hf (T : Finset V) (u : I) (hu : u ∈ S) :
        (T.filter (fun v => ¬ f v = a)).filter (fun v => f v = u) =
          T.filter (fun v => f v = u) := by
      rw [filter_filter]
      refine filter_congr fun v _ => ⟨And.right, fun hv => ⟨?_, hv⟩⟩
      exact fun e => ha ((hv.symm.trans e) ▸ hu)
    have hp (T : Finset V) :
        ∏ u ∈ S, g u ((T.filter (fun v => ¬ f v = a)).filter (fun v => f v = u)) =
          ∏ u ∈ S, g u (T.filter (fun v => f v = u)) :=
      prod_congr rfl fun u hu => congrArg (g u) (hf T u hu)
    simp only [prod_insert ha]
    have he := fairSubsets_filter_mul W (fun v => f v = a) (g a)
      (fun T => ∏ u ∈ S, g u (T.filter (fun v => f v = u)))
    simp only [hp, ih] at he
    rw [he]
    exact congrArg (_ * ·) (prod_congr rfl fun u hu => congrArg (fairSubsets (g u)) (hf W u hu))

end TFIMCKG
