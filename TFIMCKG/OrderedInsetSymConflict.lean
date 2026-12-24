module
public import TFIMCKG.OrderedInsetPhysicalBondIndex

/-! The contour Peierls extractor uses Sym2 edges. Lift the actual
typed comparison neighborhoods to Sym2 without adding fictitious
neighbors from loops and nonedges. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedInsetBondSymEmbedding (n : ℕ) : OrderedRectBond n n ↪ Sym2 (Site (n+1)) :=
  ⟨orderedInsetBondSym n,orderedInsetBondSym_injective n⟩

def orderedInsetSymConflict (n A : ℕ) (e : Sym2 (Site (n+1))) : Finset (Sym2 (Site (n+1))) :=
  if h : e∈Set.range (orderedInsetBondSym n) then
    (orderedInsetTypedConflict n A (Classical.choose h)).map (orderedInsetBondSymEmbedding n)
  else {e}

theorem orderedInsetSymConflict_image (n A : ℕ) (i : OrderedRectBond n n) :
    orderedInsetSymConflict n A (orderedInsetBondSym n i) =
      (orderedInsetTypedConflict n A i).map (orderedInsetBondSymEmbedding n) := by
  have hi : orderedInsetBondSym n i∈Set.range (orderedInsetBondSym n) := ⟨i,rfl⟩
  unfold orderedInsetSymConflict
  rw [dif_pos hi]
  rw [orderedInsetBondSym_injective n (Classical.choose_spec hi)]

theorem orderedInsetSymConflict_image_mem (n A : ℕ) (i j : OrderedRectBond n n) :
    orderedInsetBondSym n j∈orderedInsetSymConflict n A (orderedInsetBondSym n i)↔
      j∈orderedInsetTypedConflict n A i := by
  rw [orderedInsetSymConflict_image,Finset.mem_map]
  constructor
  · rintro ⟨k,hk,hki⟩
    exact orderedInsetBondSym_injective n hki ▸ hk
  · intro hi
    exact ⟨j,hi,rfl⟩

theorem orderedInsetSymConflict_self (n A : ℕ) (e : Sym2 (Site (n+1))) :
    e∈orderedInsetSymConflict n A e := by
  by_cases he : e∈Set.range (orderedInsetBondSym n)
  · obtain ⟨i,rfl⟩ := he
    apply (orderedInsetSymConflict_image_mem n A i i).mpr
    exact orderedComparisonNeighborhood_self orderedInsetBondAnchor _ i
  · simp [orderedInsetSymConflict,he]

theorem orderedInsetSymConflict_mem_range (n A : ℕ) {e f : Sym2 (Site (n+1))}
    (hf : f∈Set.range (orderedInsetBondSym n)) (he : e∈orderedInsetSymConflict n A f) :
    e∈Set.range (orderedInsetBondSym n) := by
  obtain ⟨j,rfl⟩ := hf
  rw [orderedInsetSymConflict_image,Finset.mem_map] at he
  exact he.elim fun i hi=>⟨i,hi.2⟩

theorem orderedInsetSymConflict_symm (n A : ℕ) (e f : Sym2 (Site (n+1))) :
    e∈orderedInsetSymConflict n A f↔f∈orderedInsetSymConflict n A e := by
  by_cases he : e∈Set.range (orderedInsetBondSym n)
  · obtain ⟨i,rfl⟩ := he
    by_cases hf : f∈Set.range (orderedInsetBondSym n)
    · obtain ⟨j,rfl⟩ := hf
      rw [orderedInsetSymConflict_image_mem,orderedInsetSymConflict_image_mem]
      exact orderedComparisonNeighborhood_symm orderedInsetBondAnchor _ _ _
    · constructor
      · intro hb
        have he : orderedInsetBondSym n i=f := by simpa [orderedInsetSymConflict,hf] using hb
        exact (hf ⟨i,he⟩).elim
      · intro hb
        exact (hf (orderedInsetSymConflict_mem_range n A ⟨i,rfl⟩ hb)).elim
  · by_cases hf : f∈Set.range (orderedInsetBondSym n)
    · obtain ⟨j,rfl⟩ := hf
      constructor
      · intro hb
        exact (he (orderedInsetSymConflict_mem_range n A ⟨j,rfl⟩ hb)).elim
      · intro hb
        have hf : orderedInsetBondSym n j=e := by simpa [orderedInsetSymConflict,he] using hb
        exact (he ⟨j,hf⟩).elim
    · simp [orderedInsetSymConflict,he,hf,eq_comm]

theorem orderedInsetSymConflict_card (n A : ℕ) (e : Sym2 (Site (n+1))) :
    (orderedInsetSymConflict n A e).card≤2*(4*A+5)^2 := by
  by_cases he : e∈Set.range (orderedInsetBondSym n)
  · obtain ⟨i,rfl⟩ := he
    rw [orderedInsetSymConflict_image,Finset.card_map]
    exact orderedInsetTypedConflict_card n A i
  · rw [orderedInsetSymConflict,dif_neg he,Finset.card_singleton]
    have h : 1≤(4*A+5)^2 := Nat.one_le_pow _ _ (by omega)
    omega

end TFIMCKG
