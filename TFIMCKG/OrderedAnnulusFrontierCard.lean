module
public import TFIMCKG.OrderedAnnulusRadius

/-! A uniform linear count of actual noncorner frontier columns in
one fixed ambient square or rectangle. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Finset

def orderedAnnulusFrontierSites (K H : ℕ) (c : ℕ × ℕ) (j : ℕ) :
    Finset (OrderedRectSite K H) :=
  Finset.univ.filter (orderedAnnulusNoncorner c j)

theorem orderedAnnulusFrontierSites_radius {K H : ℕ} {c : ℕ × ℕ} {j : ℕ}
    {x : OrderedRectSite K H} (hx : x ∈ orderedAnnulusFrontierSites K H c j) :
    orderedAnnulusSiteRadius c x=j := by
  have hh := (Finset.mem_filter.mp hx).2
  unfold orderedAnnulusNoncorner at hh
  unfold orderedAnnulusSiteRadius
  rcases hh with ⟨hx,hy⟩|⟨hy,hx⟩ <;> omega

private theorem orderedAnnulus_values_two (K a b : ℕ) :
    (Finset.univ.filter (fun s : Fin (K+1) => s.val=a ∨ s.val=b)).card ≤ 2 := by
  let S := Finset.univ.filter (fun s : Fin (K+1) => s.val=a ∨ s.val=b)
  have hSub : S.image Fin.val ⊆ ({a,b}:Finset ℕ) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    simpa using (Finset.mem_filter.mp hu).2
  have hc := Finset.card_le_card hSub
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hc
  exact hc.trans (by simpa only [Finset.card_singleton] using Finset.card_insert_le a {b})

private theorem orderedAnnulus_abscoord_eq (x c j : ℕ) (hj : 0<j)
    (h : max (x-c) (c-x)=j) : x=c-j ∨ x=c+j := by omega

theorem orderedAnnulusFrontierSites_card (K H : ℕ) (c : ℕ × ℕ) (j : ℕ) (hj : 0<j) :
    (orderedAnnulusFrontierSites K H c j).card ≤ 2*(K+H+2) := by
  let X := Finset.univ.filter (fun s : Fin (K+1) => s.val=c.1-j ∨ s.val=c.1+j)
  let Y := Finset.univ.filter (fun s : Fin (H+1) => s.val=c.2-j ∨ s.val=c.2+j)
  let Fx := X ×ˢ (Finset.univ : Finset (Fin (H+1)))
  let Fy := (Finset.univ : Finset (Fin (K+1))) ×ˢ Y
  have hs : orderedAnnulusFrontierSites K H c j ⊆ Fx ∪ Fy := by
    intro x hx
    have hp := (Finset.mem_filter.mp hx).2
    unfold orderedAnnulusNoncorner at hp
    apply Finset.mem_union.mpr
    rcases hp with ⟨ha,_⟩|⟨hb,_⟩
    · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        orderedAnnulus_abscoord_eq _ _ _ hj ha⟩,Finset.mem_univ _⟩)
    · exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,orderedAnnulus_abscoord_eq _ _ _ hj hb⟩⟩)
  have hx : Fx.card ≤ 2*(H+1) := by
    dsimp only [Fx]
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (orderedAnnulus_values_two ..)
  have hy : Fy.card ≤ 2*(K+1) := by
    dsimp only [Fy]
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (orderedAnnulus_values_two ..)
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le Fx Fy)
  omega

end TFIMCKG
