module

public import TFIMCKG.NewResults.Groups.Parity
import Mathlib.Tactic.NormNum

/-!
# Pairs retained under an even total

Appendix J.3.5, p. 125, L5034. Fixing the two endpoint coins leaves at
least one fair coin for parity. These probabilities precede any rod promotion.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V : Type} {M : Finset (V × V)} {T : Finset V} {e : V × V}

/-- Pairs whose two endpoints both survive thinning. -/
def retainedPairs (M : Finset (V × V)) (T : Finset V) : Finset (V × V) :=
  M.filter fun e => e.1 ∈ T ∧ e.2 ∈ T

@[simp] theorem mem_retainedPairs :
    e ∈ retainedPairs M T ↔ e ∈ M ∧ e.1 ∈ T ∧ e.2 ∈ T :=
  mem_filter

theorem retainedPairs_subset : retainedPairs M T ⊆ M :=
  filter_subset _ _

private theorem fairSubsets_mem {u : V} {W : Finset V} (hu : u ∈ W) (g : Finset V → ℝ) :
    fairSubsets (fun T => if u ∈ T then g T else 0) W =
      fairSubsets (fun T => g (insert u T)) (W.erase u) / 2 := by
  have hz : fairSubsets (fun T => if u ∈ T then g T else 0) (W.erase u) = 0 := by
    unfold fairSubsets
    rw [sum_eq_zero, zero_div]
    intro T hT
    exact ite_eq_right (notMem_mono (mem_powerset.mp hT) (notMem_erase u W))
  conv_lhs => rw [← insert_erase hu, fairSubsets_insert (notMem_erase u W), hz, zero_add]
  simp only [mem_insert_self, ↓reduceIte]

variable [Fintype V]

/-- The parity restriction costs a factor of two. -/
theorem fairSubsets_even_card (hV : 3 ≤ Fintype.card V) :
    fairSubsets (fun T : Finset V => if Even T.card then 1 else 0) univ = 1 / 2 := by
  have h : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  exact fairSubsets_even_card_add h 0

/-- Joint probability of an even total and retention of two specified vertices. -/
theorem fairSubsets_even_pair (hV : 3 ≤ Fintype.card V) {u v : V} (hne : u ≠ v) :
    fairSubsets (fun T => if Even T.card ∧ u ∈ T ∧ v ∈ T then 1 else 0) univ = 1 / 8 := by
  have hv : v ∈ univ.erase u := mem_erase.mpr ⟨hne.symm, mem_univ v⟩
  have hr : ((univ.erase u).erase v).Nonempty := by
    rw [← card_pos, card_erase_of_mem hv, card_erase_of_mem (mem_univ u), card_univ]
    omega
  have he (T : Finset V) :
      (if Even T.card ∧ u ∈ T ∧ v ∈ T then (1 : ℝ) else 0) =
      if u ∈ T then (if v ∈ T then (if Even T.card then 1 else 0) else 0) else 0 := by
    simp only [← ite_and, and_left_comm, and_comm]
  simp_rw [he]
  rw [fairSubsets_mem (mem_univ u)]
  simp only [mem_insert, hne.symm, false_or]
  rw [fairSubsets_mem hv]
  have hp : fairSubsets (fun T => if Even (insert u (insert v T) : Finset V).card
      then 1 else 0) ((univ.erase u).erase v) = 1 / 2 := by
    refine Eq.trans ?_ (fairSubsets_even_card_add hr 2)
    unfold fairSubsets
    refine congrArg (· / _) (sum_congr rfl fun T hT => ?_)
    have h := mem_powerset.mp hT
    have hu : u ∉ insert v T := fun hu => (mem_insert.mp hu).elim hne
      (notMem_mono (h.trans (erase_subset _ _)) (notMem_erase _ _))
    simp only [card_insert_of_notMem hu, card_insert_of_notMem (notMem_mono h (notMem_erase _ _))]
  rw [hp]
  norm_num

end TFIMCKG
