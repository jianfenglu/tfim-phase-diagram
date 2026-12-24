module
public import TFIMCKG.OrderedAnnulusRotatedOuterChart

/-! The literal transverse coordinates of all four windows. No
sets of configurations are identified by rotating their measured
law: only the outgoing rectangle embedding is rotated. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Finset

def orderedAnnulusFourWindows (j a : ℕ) : Finset (Fin 4 × ℕ) :=
  Finset.univ.product ((Finset.range (2*j)).filter fun b => 0<b ∧ b+a≤2*j)

def orderedAnnulusFaceLeft (B j a b : ℕ) : ℕ := B+j+1-(b+a)

def orderedAnnulusFaceRotation (q : Fin 4) : ℕ := (q.val+2)%4

def orderedAnnulusCenteredFit (B j : ℕ) (h : j≤B) : OrderedAnnulusFit (2*B) (2*B) B B j :=
  ⟨h,by omega,h,by omega⟩

theorem orderedAnnulusFaceLeft_bounds (B j a b : ℕ)
    (hB : j≤B) (ha : 0<a) (hb : 0<b) (hf : b+a≤2*j) :
    B-j<orderedAnnulusFaceLeft B j a b ∧ orderedAnnulusFaceLeft B j a b+a≤B+j := by
  unfold orderedAnnulusFaceLeft
  omega

theorem orderedAnnulusFaceWindow_reverse (B j a b x : ℕ)
    (hB : j≤B) (ha : 0<a) (hb : 0<b) (hf : b+a≤2*j)
    (hx : orderedAnnulusFaceLeft B j a b≤x ∧ x<orderedAnnulusFaceLeft B j a b+a) :
    let t := B+j-x
    b≤t ∧ t<b+a ∧ x=B+j-t := by
  unfold orderedAnnulusFaceLeft at hx
  dsimp only
  omega

theorem orderedAnnulusFourWindows_card (j a : ℕ) :
    (orderedAnnulusFourWindows j a).card≤8*j := by
  unfold orderedAnnulusFourWindows
  change (Finset.univ ×ˢ ((Finset.range (2*j)).filter fun b => 0<b ∧ b+a≤2*j)).card≤8*j
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
  have h := Finset.card_filter_le (s:=Finset.range (2*j)) (fun b => 0<b ∧ b+a≤2*j)
  rw [Finset.card_range] at h
  omega

theorem orderedAnnulusWindow_mod (L q t : ℕ) (hLt : t<L) :
    (L*q+t)%(4*L)=L*(q%4)+t := by
  have hm := Nat.mod_add_div q 4
  have hr := Nat.mod_lt q (by decide : 0<4)
  have hlt : L*(q%4)+t < 4*L := by
    have h₀ : L*(q%4)≤L*3 := Nat.mul_le_mul_left _ (by omega)
    omega
  calc
    _ = ((L*(q%4)+t)+(4*L)*(q/4))%(4*L) := by
      congr 1
      nlinarith only [congrArg (fun z : ℕ => L*z) hm]
    _ = _ := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]

theorem orderedAnnulusGoodFaceWindows_from_four {L a : ℕ} {C : ℕ → Prop}
    (h : ∀ q : Fin 4, ∀ b, 0<b → b+a≤L → ∃ t, b≤t ∧ t<b+a ∧ C (L*q.val+t)) :
    orderedAnnulusGoodFaceWindows L a (fun p => C (p%(4*L))) := by
  intro q b hb hf
  obtain ⟨t,ht,ht',hGood⟩ := h ⟨q%4,Nat.mod_lt _ (by decide)⟩ b hb hf
  refine ⟨t,ht,ht',?_⟩
  change C ((L*q+t)%(4*L))
  rwa [orderedAnnulusWindow_mod L q t (by omega)]

end TFIMCKG
