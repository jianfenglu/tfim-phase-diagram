module

public import TFIMCKG.NewResults.Groups.Classes
public import TFIMCKG.NewResults.Groups.Assignment
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum

/-!
# Even retained classes around fixed centers

Appendix J.3.4, p. 125, L5026. The precise event costs 1/2 for each
singleton class and 1/4 for each larger class. Its consequence for the
joining step only refers to the retained vertices and the assignment.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V : Type} {W S T : Finset V} {f : V → V}

/-- Every retained class has even size, and its center is retained if it is nonempty. -/
def ClassParity (S : Finset V) (f : V → V) (T : Finset V) : Prop :=
  ∀ u ∈ S, Even (T.filter (fun v => f v = u)).card ∧ (∀ v ∈ T, f v = u → u ∈ T)

/-- The thinning event in the manuscript. A center survives precisely when
its original class in `W` has at least two members. -/
def ExactClassParity (W S : Finset V) (f : V → V) (T : Finset V) : Prop :=
  ∀ u ∈ S, Even (T.filter (fun v => f v = u)).card ∧
    (u ∈ T ↔ 1 < (W.filter (fun v => f v = u)).card)

/-- A retained vertex in the assigned region has its center available for joining. -/
theorem ClassParity.mem_center (hp : ClassParity S f T)
    (hassign : ∀ v ∈ W, f v ∈ S) (hT : T ⊆ W) {v : V} (hv : v ∈ T) : f v ∈ T :=
  (hp (f v) (hassign v (hT hv))).2 v hv rfl

theorem ExactClassParity.classParity (hp : ExactClassParity W S f T) (hS : S ⊆ W)
    (hfix : ∀ u ∈ S, f u = u) (hT : T ⊆ W) : ClassParity S f T := by
  intro u hu
  refine ⟨(hp u hu).1, fun v hv he => ?_⟩
  by_cases e : v = u
  · exact e ▸ hv
  exact (hp u hu).2.mpr (one_lt_card.mpr ⟨v, mem_filter.mpr ⟨hT hv, he⟩,
    u, mem_filter.mpr ⟨hS hu, hfix u hu⟩, e⟩)

/-- Any nonempty set of fair coins makes the resulting cardinality equally
likely to have either parity, even with a fixed offset. -/
theorem fairSubsets_even_card_add (hW : W.Nonempty) (k : ℕ) :
    fairSubsets (fun T => if Even (T.card + k) then 1 else 0) W = 1 / 2 := by
  obtain ⟨a, ha⟩ := hW
  rw [← insert_erase ha, fairSubsets_insert (notMem_erase a W)]
  refine congrArg (· / 2) ?_
  refine Eq.trans ?_ (fairSubsets_one (W.erase a))
  unfold fairSubsets
  rw [← add_div, ← sum_add_distrib]
  refine congrArg (· / _) (sum_congr rfl fun T hT => ?_)
  have hn := notMem_mono (mem_powerset.mp hT) (notMem_erase a W)
  rw [card_insert_of_notMem hn, add_right_comm]
  by_cases he : Even (T.card + k) <;> simp [Nat.even_add_one, he]

/-- A singleton must be absent. Otherwise the center must be present and
the remaining nonempty set must contribute an odd number of vertices. -/
theorem fairSubsets_center_parity {u : V} (hu : u ∈ W) :
    fairSubsets (fun T => if Even T.card ∧ (u ∈ T ↔ 1 < W.card) then 1 else 0) W =
      if 1 < W.card then 1 / 4 else 1 / 2 := by
  have hn := notMem_erase u W
  rw [← insert_erase hu, card_insert_of_notMem hn, fairSubsets_insert hn]
  by_cases h : W.erase u = ∅
  · rw [h]
    simp [fairSubsets, -sum_boole]
  have hne := nonempty_iff_ne_empty.mpr h
  have hsize : 1 < (W.erase u).card + 1 := Nat.succ_lt_succ (card_pos.mpr hne)
  simp only [hsize, iff_true, mem_insert_self, and_true, ↓reduceIte]
  have hoff : fairSubsets (fun T => if Even T.card ∧ u ∈ T then 1 else 0) (W.erase u) = 0 := by
    unfold fairSubsets
    rw [sum_eq_zero, zero_div]
    intro T hT
    exact ite_eq_right fun ht => hn (mem_powerset.mp hT ht.2)
  have hon : fairSubsets (fun T => if Even (insert u T : Finset V).card then 1 else 0)
      (W.erase u) = 1 / 2 := by
    refine Eq.trans ?_ (fairSubsets_even_card_add hne 1)
    unfold fairSubsets
    refine congrArg (· / _) (sum_congr rfl fun T hT => ?_)
    simp only [card_insert_of_notMem (notMem_mono (mem_powerset.mp hT) hn)]
  rw [hoff, hon]
  norm_num

/-- The class events depend on disjoint sets of coins. -/
theorem fairSubsets_exactClassParity (hS : S ⊆ W) (hfix : ∀ u ∈ S, f u = u) :
    fairSubsets (fun T => if ExactClassParity W S f T then 1 else 0) W =
      ∏ u ∈ S, if 1 < (W.filter (fun v => f v = u)).card then 1 / 4 else 1 / 2 := by
  let P (u : V) (A : Finset V) := Even A.card ∧ (u ∈ A ↔ 1 < (W.filter (fun v => f v = u)).card)
  have he (T : Finset V) :
      (if ExactClassParity W S f T then (1 : ℝ) else 0) =
        ∏ u ∈ S, if P u (T.filter (fun v => f v = u)) then 1 else 0 := by
    have hp : ExactClassParity W S f T ↔ ∀ u ∈ S, P u (T.filter (fun v => f v = u)) := by
      unfold ExactClassParity
      refine forall_congr' fun u => forall_congr' fun hu => ?_
      simp only [P, mem_filter, hfix u hu, and_true]
    rw [prod_boole]
    exact if_congr hp rfl rfl
  simp_rw [he]
  rw [fairSubsets_prod_fibers W S f (fun u A => if P u A then 1 else 0)]
  exact prod_congr rfl fun u hu =>
    fairSubsets_center_parity (mem_filter.mpr ⟨hS hu, hfix u hu⟩)

theorem fairSubsets_exactClassParity_ge (hS : S ⊆ W) (hfix : ∀ u ∈ S, f u = u) :
    (1 / 4 : ℝ) ^ S.card ≤
      fairSubsets (fun T => if ExactClassParity W S f T then 1 else 0) W := by
  rw [fairSubsets_exactClassParity hS hfix, ← prod_const]
  refine prod_le_prod₀ (fun _ _ => by norm_num) fun u _ => ?_
  split <;> norm_num

/-- The parity and center requirements for joining cost at most a factor
of four per center, uniformly in the sizes of the classes. -/
theorem fairSubsets_classParity_ge (hS : S ⊆ W) (hfix : ∀ u ∈ S, f u = u) :
    (1 / 4 : ℝ) ^ S.card ≤ fairSubsets (fun T => if ClassParity S f T then 1 else 0) W := by
  refine (fairSubsets_exactClassParity_ge hS hfix).trans ?_
  unfold fairSubsets
  refine div_le_div_of_nonneg_right (sum_le_sum fun T hT => ?_) (by positivity)
  by_cases hp : ExactClassParity W S f T
  · rw [ite_eq_left hp, ite_eq_left (hp.classParity hS hfix (mem_powerset.mp hT))]
  rw [ite_eq_right hp]
  split <;> norm_num

end TFIMCKG
