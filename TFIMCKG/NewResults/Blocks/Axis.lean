module

public import TFIMCKG.Geometry
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat

/-!
# Induced axes for recursive blocks

Appendix K.4.2, p. 151, L5672–5674. In this variant each exclusive core has
width `q = n / 4`. Removing either core gives a free axis of length `n - q`.
On the circle the two overlaps have lengths `q` and `n - 3*q`, so the
construction includes all remainders modulo four.
-/

@[expose] public section

namespace TFIMCKG

/-- An induced copy of a free interval or periodic axis in an ambient coordinate. -/
structure BlockAxis (L : ℕ) (b : Boundary) (n : ℕ) (c : Boundary) where
  toEmbedding : Fin n ↪ Fin L
  neighbor : ∀ i j, coordinateNeighbor b (toEmbedding i) (toEmbedding j) =
    coordinateNeighbor c i j

/-- The first core starts at zero. The second ends at the free endpoint or
lies across the first overlap on a periodic axis. -/
def blockAxisCore (n : ℕ) (c : Boundary) (side : Bool) : Finset (Fin n) :=
  let q := n / 4
  match side, c with
  | false, _ => Finset.univ.filter fun i => i.val < q
  | true, .free => Finset.univ.filter fun i => n - q ≤ i.val
  | true, .periodic => Finset.univ.filter fun i => 2 * q ≤ i.val ∧ i.val < 3 * q

namespace BlockAxis

variable {L n : ℕ} {b c : Boundary}

/-- The ambient coordinate with its original boundary. -/
def id (L : ℕ) (b : Boundary) : BlockAxis L b L b where
  toEmbedding := Function.Embedding.refl _
  neighbor _ _ := rfl

variable (A : BlockAxis L b n c)

/-- All coordinates occupied by the axis. -/
def full : Finset (Fin L) := Finset.univ.map A.toEmbedding

/-- The image of one exclusive core in the ambient coordinate. -/
def core (side : Bool) : Finset (Fin L) :=
  (blockAxisCore n c side).map A.toEmbedding

@[simp] theorem full_id (L : ℕ) (b : Boundary) : (id L b).full = Finset.univ :=
  Finset.map_refl

@[simp] theorem card_full : A.full.card = n := by
  rw [full, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem core_subset (side : Bool) : A.core side ⊆ A.full :=
  Finset.map_subset_map.mpr (Finset.subset_univ _)

@[simp] theorem card_core (side : Bool) : (A.core side).card = n / 4 := by
  let a := match side, c with
    | false, _ => 0
    | true, .free => n - n / 4
    | true, .periodic => 2 * (n / 4)
  have ha : a + n / 4 ≤ n := by
    cases side <;> cases c <;> dsimp [a] <;> omega
  have he : blockAxisCore n c side = (Finset.Ico a (a + n / 4)).attachFin
      (fun _ hi => (Finset.mem_Ico.mp hi).2.trans_le ha) := by
    ext i
    rw [Finset.mem_attachFin, Finset.mem_Ico]
    cases side <;> cases c <;>
      simp only [blockAxisCore, a, Finset.mem_filter, Finset.mem_univ, true_and] <;> omega
  rw [core, Finset.card_map, he, Finset.card_attachFin, Nat.card_Ico, Nat.add_sub_cancel_left]

theorem disjoint_core : Disjoint (A.core false) (A.core true) := by
  apply (Finset.disjoint_map A.toEmbedding).mpr
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  cases c <;> simp only [blockAxisCore, Finset.mem_filter] at hi hj <;> omega

/-- The exclusive cores have no bond between them, including across the seam. -/
theorem coordinateNeighbor_core_eq_false (hn : 4 ≤ n) {i j : Fin L}
    (hi : i ∈ A.core false) (hj : j ∈ A.core true) :
    coordinateNeighbor b i j = false := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hj
  rw [A.neighbor]
  cases c <;> simp only [blockAxisCore, Finset.mem_filter] at hx hy
  · simp only [coordinateNeighbor, decide_eq_false_iff_not]
    omega
  · simp only [coordinateNeighbor, decide_eq_false_iff_not,
      Nat.mod_eq_of_lt (show x.val + 1 < n by omega),
      Nat.mod_eq_of_lt (show y.val + 1 < n by omega)]
    omega

theorem coordinateNeighbor_core_eq_false_rev (hn : 4 ≤ n) {i j : Fin L}
    (hi : i ∈ A.core false) (hj : j ∈ A.core true) :
    coordinateNeighbor b j i = false := by
  rw [← A.coordinateNeighbor_core_eq_false hn hi hj]
  cases b <;> simp only [coordinateNeighbor, or_comm]

variable {m : ℕ}

/-- Enumerate a proper arc, wrapping once if necessary. -/
private def arc (h : m < n) (a : ℕ) : Fin m ↪ Fin n where
  toFun i := ⟨(a + i.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt h)⟩
  inj' := by
    intro i j hij
    have he : a + i.val ≡ a + j.val [MOD n] := congrArg Fin.val hij
    exact Fin.ext ((Nat.ModEq.add_left_cancel' a he).eq_of_lt_of_lt
      (i.isLt.trans h) (j.isLt.trans h))

private theorem arc_neighbor (h : m < n) (a : ℕ) (c : Boundary)
    (ha : c = .free → a + m ≤ n) (i j : Fin m) :
    coordinateNeighbor c (arc h a i) (arc h a j) = coordinateNeighbor .free i j := by
  cases c with
  | free =>
    have hval (x : Fin m) : (arc h a x).val = a + x.val :=
      Nat.mod_eq_of_lt ((Nat.add_lt_add_left x.isLt a).trans_le (ha rfl))
    simp only [coordinateNeighbor, hval, Nat.add_assoc, Nat.add_left_cancel_iff]
  | periodic =>
    -- Cancel the common rotation. Since m < n, even the last successor
    -- before rotation lies strictly below the modulus.
    have step (x y : Fin m) :
        ((arc h a x).val + 1) % n = (arc h a y).val ↔ x.val + 1 = y.val := by
      change ((a + x.val) % n + 1) % n = (a + y.val) % n ↔ _
      rw [Nat.mod_add_mod, Nat.add_assoc]
      constructor
      · intro hxy
        have he : a + (x.val + 1) ≡ a + y.val [MOD n] := hxy
        exact (Nat.ModEq.add_left_cancel' a he).eq_of_lt_of_lt (by omega) (y.isLt.trans h)
      · intro hxy
        rw [hxy]
    simp only [coordinateNeighbor, step]

/-- Start of the complement. For the second periodic core the arc consists
of `[3*q,n)` followed by `[0,2*q)`. -/
private def arcStart (n : ℕ) (c : Boundary) (side : Bool) : ℕ :=
  match side, c with
  | false, _ => n / 4
  | true, .free => 0
  | true, .periodic => 3 * (n / 4)

private theorem arc_notMem (h : n - n / 4 < n) (c : Boundary) (side : Bool)
    (i : Fin (n - n / 4)) :
    arc h (arcStart n c side) i ∉ blockAxisCore n c side := by
  have ha : arcStart n c side < n := by
    cases side <;> cases c <;> dsimp [arcStart] <;> omega
  have hv : arcStart n c side + i.val = (arc h (arcStart n c side) i).val +
      if arcStart n c side + i.val < n then 0 else n := by
    have he := Nat.mod_add_mod_eq (a := arcStart n c side) (b := i.val) (c := n)
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (i.isLt.trans h)] at he
  intro hi
  by_cases hwrap : arcStart n c side + i.val < n <;>
    simp only [hwrap, ite_true, ite_false] at hv <;>
    cases side <;> cases c <;>
    simp only [blockAxisCore, Finset.mem_filter] at hi <;>
    simp only [arcStart] at hi hv hwrap <;> omega

/-- Deleting either exclusive core leaves a free axis, induced in the same
ambient coordinate as its parent. -/
theorem child (hn : 4 ≤ n) (side : Bool) :
    ∃ A' : BlockAxis L b (n - n / 4) .free, A'.full = A.full \ A.core side := by
  have h : n - n / 4 < n := by omega
  have ha : c = .free → arcStart n c side + (n - n / 4) ≤ n := by
    rintro rfl
    cases side <;> dsimp [arcStart] <;> omega
  let f := arc h (arcStart n c side)
  let A' : BlockAxis L b (n - n / 4) .free :=
    ⟨f.trans A.toEmbedding, fun i j =>
      (A.neighbor (f i) (f j)).trans (arc_neighbor h _ c ha i j)⟩
  refine ⟨A', Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · change Finset.univ.map (f.trans A.toEmbedding) ⊆ _
    rw [← Finset.map_map, full, core, ← Finset.map_sdiff, Finset.map_subset_map]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, arc_notMem h c side i⟩
  · rw [Finset.card_sdiff_of_subset (A.core_subset side), A.card_full, A.card_core, A'.card_full]

end BlockAxis
end TFIMCKG
