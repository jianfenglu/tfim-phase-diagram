module

public import TFIMCKG.NewResults.Blocks.Rectangle
public import TFIMCKG.NewResults.Walls.Incidence

/-!
# Reading the wall energy in the parent chart

The long direction can be either spatial axis. Decompose the ordered
incidences into longitudinal and transverse sums on the parent, before
selecting a connected component of the overlap.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {L n h : ℕ} {b c d : Boundary}

theorem coordinateNeighbor_self_eq_false (c : Boundary) (hn : 2 ≤ n) (i : Fin n) :
    coordinateNeighbor c i i = false := by
  have hm : (i.val + 1) % n ≠ i.val := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with h|h
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [show i.val + 1 = n from h,Nat.mod_self]
      omega
  cases c <;> simp [coordinateNeighbor,hm]

namespace BlockAxis

variable (A : BlockAxis L b n c) (B : BlockAxis L b h d) (turn : Bool)

/-- Induced chart with the long axis first. -/
def point : Fin n × Fin h ↪ Site L where
  toFun x := if turn then (B.toEmbedding x.2,A.toEmbedding x.1)
    else (A.toEmbedding x.1,B.toEmbedding x.2)
  inj' := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    cases turn <;> simp [and_comm]

theorem point_mem (x : Fin n × Fin h) :
    A.point B turn x ∈ blockRectangle turn A.full B.full := by
  cases turn <;> simp [point,blockRectangle,full]

theorem point_core (x : Fin n × Fin h) (side : Bool) :
    A.point B turn x ∈ blockRectangle turn (A.core side) B.full ↔
      x.1 ∈ blockAxisCore n c side := by
  cases turn <;> simp [point,blockRectangle,full,core]

theorem map_point :
    Finset.univ.map (A.point B turn) = blockRectangle turn A.full B.full := by
  refine Finset.eq_of_subset_of_card_le ?sub ?_
  case sub =>
    intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hx
    exact A.point_mem B turn v
  simp [blockRectangle_card]

private theorem adjacent_point (hn : 2 ≤ n) (hh : 2 ≤ h)
    (i k : Fin n) (j l : Fin h) :
    adjacent b (A.point B turn (i,j)) (A.point B turn (k,l)) = true ↔
      (j = l ∧ coordinateNeighbor c i k) ∨ (i = k ∧ coordinateNeighbor d j l) := by
  have hi : i = k → coordinateNeighbor c i k ≠ true := by
    rintro rfl
    simp [coordinateNeighbor_self_eq_false c hn]
  have hj : j = l → coordinateNeighbor d j l ≠ true := by
    rintro rfl
    simp [coordinateNeighbor_self_eq_false d hh]
  cases turn <;> simp [point,adjacent,A.neighbor,B.neighbor] <;> tauto

theorem sum_adjacent_point (hn : 2 ≤ n) (hh : 2 ≤ h)
    (i : Fin n) (j : Fin h) (f : Site L → ℝ)
    (hs : ∀ x, x ∉ blockRectangle turn A.full B.full → f x = 0) :
    (∑ x, if adjacent b (A.point B turn (i,j)) x then f x else 0) =
      (∑ k, if coordinateNeighbor c i k then f (A.point B turn (k,j)) else 0) +
      (∑ l, if coordinateNeighbor d j l then f (A.point B turn (i,l)) else 0) := by
  let F (x : Site L) := if adjacent b (A.point B turn (i,j)) x then f x else 0
  have hf : (∑ x, F x) = ∑ x, F (A.point B turn x) := by
    rw [← Finset.sum_map, map_point]
    exact (Finset.sum_subset (Finset.subset_univ _) (by
      intro x _ hx; simp [F,hs x hx])).symm
  have he (k : Fin n) (l : Fin h) :
      F (A.point B turn (k,l)) =
        (if j = l then if coordinateNeighbor c i k then f (A.point B turn (k,j)) else 0 else 0) +
        (if i = k then if coordinateNeighbor d j l then f (A.point B turn (i,l)) else 0 else 0) := by
    simp only [F,adjacent_point A B turn hn hh]
    by_cases hi : i = k <;> by_cases hj : j = l
    · subst k l
      simp [coordinateNeighbor_self_eq_false c hn,coordinateNeighbor_self_eq_false d hh]
    · subst k; simp [hj]
    · subst l; simp [hi]
    · simp [hi,hj]
  refine hf.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [he,Finset.sum_add_distrib,Fintype.sum_ite_eq]
  rw [add_right_inj,Finset.sum_comm]
  simp

end BlockAxis

end TFIMCKG
