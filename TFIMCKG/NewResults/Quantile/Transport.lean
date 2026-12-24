module

public import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Transport of anchors between shifts

Appendix J.2.5, p. 121, L4938. Each anchor has its own permutation of
the shifts. Count pairs by anchor to transport them, then by shift to
obtain many targets even after discarding the exceptional shifts.
-/

public section
namespace TFIMCKG
open scoped Classical
open Finset

variable {V Z : Type} [Fintype V]

private theorem sum_card_by_anchor (S : Finset Z) (A : Z → Finset V) :
    (∑ z ∈ S, (A z).card) = ∑ v, (S.filter fun z => v ∈ A z).card := by
  simpa only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter, univ_inter] using
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S) (t := univ) (fun z v => v ∈ A z)

variable [Fintype Z]

private theorem sum_card_transport (S : Finset Z) (src tgt : Z → Finset V)
    (σ : V → Equiv.Perm Z) (bad : V → Finset Z)
    (hmap : ∀ z ∈ S, ∀ v ∈ src z, z ∉ bad v → v ∈ tgt (σ v z)) :
    (∑ z ∈ S, (src z).card) ≤ (∑ z, (tgt z).card) + ∑ v, (bad v).card := by
  rw [sum_card_by_anchor S src, sum_card_by_anchor univ tgt, ← sum_add_distrib]
  refine sum_le_sum fun v _ => card_le_card_sdiff_add_card.trans (Nat.add_le_add_right ?_ _)
  refine card_le_card_of_injOn (σ v) ?_ (σ v).injective.injOn
  intro z hz
  obtain ⟨hz', hb⟩ := mem_sdiff.mp hz
  obtain ⟨hS, hv⟩ := mem_filter.mp hz'
  exact mem_filter.mpr ⟨mem_univ _, hmap z hS v hv hb⟩

private theorem sum_card_targets_le (U : Finset Z) (tgt : Z → Finset V)
    (hU : ∀ z ∉ U, 1000000 * (tgt z).card < Fintype.card V) :
    1000000 * (∑ z, (tgt z).card) ≤
      Fintype.card Z * Fintype.card V + 1000000 * (U.card * Fintype.card V) := by
  have h (z : Z) : 1000000 * (tgt z).card ≤ Fintype.card V +
      if z ∈ U then 1000000 * Fintype.card V else 0 := by
    split
    · exact (Nat.mul_le_mul_left _ (card_le_univ _)).trans (Nat.le_add_left _ _)
    · rename_i hz
      rw [Nat.add_zero]
      exact (hU z hz).le
  have hs := sum_le_sum (s := univ) fun z _ => h z
  rw [← mul_sum, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id,
    Nat.mul_left_comm U.card] at hs
  exact hs

/-- If one in ten anchors is available on each source shift, at least
one in a million shifts survives the discard and has at least one in
a million target anchors. The exceptional sets can depend on the anchor. -/
theorem many_target_shifts [Nonempty V] [Nonempty Z] (S D : Finset Z)
    (src tgt : Z → Finset V) (σ : V → Equiv.Perm Z) (bad : V → Finset Z)
    (hS : Fintype.card Z ≤ 20000 * S.card)
    (hD : 100 * D.card ≤ S.card)
    (hsrc : ∀ z ∈ S, Fintype.card V ≤ 10 * (src z).card)
    (hbad : ∀ v, 1000000 * (bad v).card ≤ Fintype.card Z)
    (hmap : ∀ z ∈ S, ∀ v ∈ src z, z ∉ bad v → v ∈ tgt (σ v z)) :
    Fintype.card Z ≤ 1000000 * (univ.filter fun z =>
      z ∉ D ∧ Fintype.card V ≤ 1000000 * (tgt z).card).card := by
  let G := univ.filter fun z => z ∉ D ∧ Fintype.card V ≤ 1000000 * (tgt z).card
  change Fintype.card Z ≤ 1000000 * G.card
  have htarget := sum_card_targets_le (D ∪ G) tgt (by
    intro z hz
    apply lt_of_not_ge
    intro h
    exact hz (mem_union.mpr (.inr (mem_filter.mpr
      ⟨mem_univ _, fun hd => hz (mem_union.mpr (.inl hd)), h⟩))))
  have htransport := sum_card_transport S src tgt σ bad hmap
  have hsource := sum_le_sum hsrc
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum] at hsource
  have hloss := sum_le_sum (s := univ) fun v _ => hbad v
  rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id,
    Nat.mul_comm (Fintype.card V)] at hloss
  have hs := Nat.mul_le_mul_right (Fintype.card V) hS
  have hd := Nat.mul_le_mul_right (Fintype.card V) hD
  have hu := Nat.mul_le_mul_right (Fintype.card V) (card_union_le D G)
  rw [Nat.mul_assoc] at hs hd
  rw [Nat.add_mul] at hu
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := V))
  rw [Nat.mul_assoc]
  omega

end TFIMCKG
