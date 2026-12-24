module
public import TFIMCKG.DisorderedResamplingSupport
public import TFIMCKG.DisorderedBreadthFirstOrder
/-! Finite dependence sets are represented by padded labels. Repeated
labels do not increase the true support, and dummy labels contribute
no support. The true set is bounded by the number of potential slots. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical
variable {V : Type*} [DecidableEq V]

def disorderedPadLabels (D : Finset V) (b : ℕ) (u : Fin b) : Option V :=
  if h : u.val<D.card then
    some (((Fintype.equivFin D).symm (Fin.cast (Fintype.card_coe D).symm ⟨u.val,h⟩)).val)
    else none

theorem disorderedPadLabels_range (D : Finset V) (b : ℕ) (hb : D.card≤b) (v : V) :
    (∃ u : Fin b,disorderedPadLabels D b u=some v) ↔ v∈D := by
  constructor
  · rintro ⟨u,hu⟩
    unfold disorderedPadLabels at hu
    split at hu
    · rename_i h
      obtain ⟨hEq⟩ := hu
      exact ((Fintype.equivFin D).symm (Fin.cast (Fintype.card_coe D).symm ⟨u.val,h⟩)).2
    · simp at hu
  · intro hv
    let q : D := ⟨v,hv⟩
    let i := Fin.cast (Fintype.card_coe D) ((Fintype.equivFin D) q)
    refine ⟨Fin.castLE hb i,?_⟩
    unfold disorderedPadLabels
    have hi : (Fin.castLE hb i).val<D.card := i.isLt
    rw [dite_eq_left hi]
    have hEq : Fin.cast (Fintype.card_coe D).symm ⟨(Fin.castLE hb i).val,hi⟩ =
        (Fintype.equivFin D) q := by
      apply Fin.ext
      rfl
    rw [hEq,(Fintype.equivFin D).symm_apply_apply]

theorem disorderedLabel_support_card {S : Finset V} {b : ℕ} (label : Fin b→Option V)
    (h : ∀ v∈S,∃ u,label u=some v) : S.card≤b := by
  calc
    S.card = (S.map ⟨Option.some,Option.some_injective _⟩).card := by simp
    _ ≤ ((Finset.univ : Finset (Fin b)).image label).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨i,hi⟩ := h v hv
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_image_le
    _ = _ := by simp

end TFIMCKG
