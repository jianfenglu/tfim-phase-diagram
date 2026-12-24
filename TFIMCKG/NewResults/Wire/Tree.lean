module

public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max

/-!
# Counting a strictly laminar family of leaf sets

Appendix J.9.3, p. 140, L5389. A family of nonempty leaf sets that
are disjoint or strictly nested has at most twice as many members
as there are leaves. For a nonempty ambient set the induction saves
one member, which pays for the root when two subfamilies are joined.
-/

public section
namespace TFIMCKG.Wire
open Finset
open scoped Classical

/-- The strict inclusions exclude multiple indices for the same leaf set. -/
theorem card_le_twice_of_laminar {I L : Type*} [Fintype I] [Fintype L] (B : I → Finset L)
    (hne : ∀ i, (B i).Nonempty)
    (hlam : ∀ i j, i ≠ j → Disjoint (B i) (B j) ∨ B i ⊂ B j ∨ B j ⊂ B i) :
    Fintype.card I ≤ 2 * Fintype.card L := by
  have hinj : Function.Injective B := by
    intro i j hij
    by_contra h
    rcases hlam i j h with hd | hs | hs
    · obtain ⟨x, hx⟩ := hne i
      exact disjoint_left.mp hd hx (hij ▸ hx)
    · exact (Finset.ssubset_iff_subset_ne.mp hs).2 hij
    exact (Finset.ssubset_iff_subset_ne.mp hs).2 hij.symm
  let C (U : Finset L) := univ.filter fun i => B i ⊆ U
  have bound (U : Finset L) (hU : U.Nonempty) : (C U).card + 1 ≤ 2 * U.card := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      let P := univ.filter fun i => B i ⊂ U
      have full (i : I) (hi : i ∈ C U \ P) : B i = U := by
        obtain ⟨hi, hp⟩ := mem_sdiff.mp hi
        by_contra h
        exact hp (mem_filter.mpr ⟨mem_univ _, Finset.ssubset_iff_subset_ne.mpr
          ⟨(mem_filter.mp hi).2, h⟩⟩)
      have hroot : (C U \ P).card ≤ 1 :=
        card_le_one.mpr fun i hi j hj => hinj ((full i hi).trans (full j hj).symm)
      have hcount := card_le_card_sdiff_add_card (s := C U) (t := P)
      rcases P.eq_empty_or_nonempty with hempty | hp
      · have := card_pos.mpr hU
        have hzero := card_eq_zero.mpr hempty
        omega
      obtain ⟨i, hi, hmax⟩ := P.exists_max_image (fun j => (B j).card) hp
      have hproper : B i ⊂ U := (mem_filter.mp hi).2
      have hsplit : P ⊆ C (B i) ∪ C (U \ B i) := by
        intro j hj
        apply mem_union.mpr
        by_cases hji : j = i
        · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hji ▸ Subset.rfl⟩)
        rcases hlam j i hji with hd | hs | hs
        · exact Or.inr (mem_filter.mpr ⟨mem_univ _, subset_sdiff.mpr
            ⟨(mem_filter.mp hj).2.1, hd⟩⟩)
        · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hs.1⟩)
        exact (not_lt_of_ge (hmax j hj) (card_lt_card hs)).elim
      have hcover := (card_le_card hsplit).trans (card_union_le _ _)
      have hleft := ih _ hproper (hne i)
      have hright := ih _ (sdiff_ssubset hproper.1 (hne i)) (sdiff_nonempty.mpr hproper.2)
      have hsize := card_sdiff_add_card_eq_card hproper.1
      omega
  rcases isEmpty_or_nonempty I with h | h
  · simp
  obtain ⟨i⟩ := h
  have h := bound univ ((hne i).mono (subset_univ _))
  simpa [C] using (Nat.le_of_succ_le h)

end TFIMCKG.Wire
