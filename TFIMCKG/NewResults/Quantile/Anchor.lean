module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting missed contacts at an anchor

Appendix J.2.5, pp. 121–122, L4918 and L4938. The two families are the two
color classes of a finite vertex type. We count missing contacts at a fixed
shift, before applying the shift permutation associated to the anchor.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
open Finset

variable {V : Type*} [Fintype V]

/-- Neighbors of a vertex in the cross-contact relation. -/
def crossNeighbors (E : V → V → Prop) (v : V) : Finset V :=
  univ.filter (E v)

/-- Vertices whose cross degree is strictly less than `m / 100`. -/
def lowVertices (m : ℕ) (E : V → V → Prop) : Finset V :=
  univ.filter fun v => (crossNeighbors E v).card * 100 < m

/-- Opposite low-degree vertices missed by the anchor `v`. -/
def missedLow (color : V → Bool) (m : ℕ) (E : V → V → Prop) (v : V) : Finset V :=
  (lowVertices m E).filter fun u => color v ≠ color u ∧ ¬ E v u

/-- Summing over all anchors gives an average of at least `99 L / 400`
missed opposite vertices, where `L` is the number of low-degree vertices. -/
theorem sum_card_missedLow_ge (color : V → Bool) {m : ℕ} {E : V → V → Prop}
    (_hm : 0 < m)
    (hsize : ∀ b, m ≤ (univ.filter fun v => color v = b).card ∧
      (univ.filter fun v => color v = b).card ≤ 2 * m)
    (hsym : ∀ x y, E x y → E y x) :
    99 * (lowVertices m E).card * Fintype.card V ≤
      400 * ∑ v, (missedLow color m E v).card := by
  have hN : Fintype.card V ≤ 4 * m := by
    have hsub : univ ⊆ (univ.filter fun v => color v = false) ∪
        (univ.filter fun v => color v = true) := by
      intro v _
      cases hv : color v <;> simp [hv]
    have hn := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_univ] at hn
    have h₁ := (hsize false).2
    have h₂ := (hsize true).2
    omega
  have hsum : (∑ v, (missedLow color m E v).card) =
      ∑ u ∈ lowVertices m E, (univ.filter fun v => color v ≠ color u ∧ ¬ E v u).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := univ) (t := lowVertices m E) (fun v u => color v ≠ color u ∧ ¬ E v u)
  have hdeg (u : V) (hu : u ∈ lowVertices m E) :
      99 * Fintype.card V ≤ 400 * (univ.filter fun v => color v ≠ color u ∧ ¬ E v u).card := by
    have hsub : (univ.filter fun v => color v = !color u) ⊆
        (univ.filter fun v => color v ≠ color u ∧ ¬ E v u) ∪ crossNeighbors E u := by
      intro v hv
      by_cases he : E v u
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, hsym v u he⟩))
      · have hne : color v ≠ color u := by
          rw [(mem_filter.mp hv).2]
          cases color u <;> decide
        exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _, hne, he⟩))
    have hbound := (hsize (!color u)).1.trans ((card_le_card hsub).trans (card_union_le _ _))
    have hlow : (crossNeighbors E u).card * 100 < m := (mem_filter.mp hu).2
    omega
  calc
    _ = ∑ _u ∈ lowVertices m E, 99 * Fintype.card V := by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id]
      ring
    _ ≤ ∑ u ∈ lowVertices m E, 400 * (univ.filter fun v => color v ≠ color u ∧ ¬ E v u).card :=
      sum_le_sum hdeg
    _ = _ := by rw [← mul_sum, hsum]

/-- At least one in ten anchors misses at least `L / 8` opposite low-degree
vertices. Here `L` counts low-degree vertices of both colors, and may be zero. -/
theorem card_anchors_ge (color : V → Bool) {m : ℕ} {E : V → V → Prop}
    (hm : 0 < m)
    (hsize : ∀ b, m ≤ (univ.filter fun v => color v = b).card ∧
      (univ.filter fun v => color v = b).card ≤ 2 * m)
    (hsym : ∀ x y, E x y → E y x) :
    Fintype.card V ≤ 10 * (univ.filter fun v =>
      (lowVertices m E).card ≤ 8 * (missedLow color m E v).card).card := by
  let L := (lowVertices m E).card
  let f (v : V) := (missedLow color m E v).card
  let A := univ.filter fun v => L ≤ 8 * f v
  change Fintype.card V ≤ 10 * A.card
  have hlow : 99 * L * Fintype.card V ≤ 400 * ∑ v, f v :=
    sum_card_missedLow_ge color hm hsize hsym
  rcases Nat.eq_zero_or_pos L with hzero | hpos
  · simp [A, hzero]
    omega
  have hu (v : V) : 8 * f v ≤ L + if L ≤ 8 * f v then 7 * L else 0 := by
    have hf : f v ≤ L := card_filter_le _ _
    split <;> omega
  have hs := sum_le_sum (s := univ) fun v _ => hu v
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id] at hs
  change 8 * ∑ v, f v ≤ Fintype.card V * L + A.card * (7 * L) at hs
  apply Nat.le_of_mul_le_mul_left _ hpos
  linarith only [hlow, hs, Nat.zero_le (L * A.card)]

end TFIMCKG
