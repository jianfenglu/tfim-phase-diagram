module
public import TFIMCKG.OrderedTwoFieldStrip
public import TFIMCKG.OrderedRectangleCrossing

/-! Interior, end, and isolated side columns in the exact side-cut
rectangle used in the pinned pressure proof. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedFinWithEndEquiv (h : ℕ) : (Fin h ⊕ Bool) ≃ Fin (h+2) where
  toFun
    | .inl i => i.succ.castSucc
    | .inr false => 0
    | .inr true => Fin.last (h+1)
  invFun i :=
    if h0 : i.val = 0 then .inr false
    else if h1 : i.val = h+1 then .inr true
    else .inl ⟨i.val-1,by have := i.isLt; omega⟩
  left_inv := by
    rintro (i|b)
    · have hi := i.isLt
      have h0 : ((i.succ.castSucc : Fin (h+2)).val : ℕ) ≠ 0 := by simp
      have h1 : ((i.succ.castSucc : Fin (h+2)).val : ℕ) ≠ h+1 := by simp; omega
      simp only [h0,dite_false,h1]
      congr 1
    · cases b <;> simp
  right_inv := by
    intro i
    dsimp only
    split_ifs with h0 h1
    · exact Fin.ext h0.symm
    · exact Fin.ext h1.symm
    · apply Fin.ext
      dsimp
      omega

abbrev OrderedPinShellVertex (n h : ℕ) := (Fin (n+1) × Bool) ⊕ (Bool × Fin (h+1))
abbrev OrderedPinSideBond (h : ℕ) := Bool × Fin (h+1)

def orderedPinRectVertices (n h : ℕ) :
    OrderedRectSite n h ⊕ OrderedPinShellVertex n h ≃ RectPinVertex n (h+1) :=
  ((Equiv.sumAssoc _ _ _).symm).trans
    (Equiv.sumCongr ((Equiv.prodSumDistrib _ _ _).symm.trans
      (Equiv.prodCongr (Equiv.refl _) (orderedFinWithEndEquiv (h+1)))) (Equiv.refl _))

def orderedPinRectBonds (n h : ℕ) :
    (OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ OrderedPinSideBond h ≃ RectPinEdge n (h+1) :=
  Equiv.sumCongr
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumComm _ _).trans
      (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
        ((Equiv.prodSumDistrib _ _ _).symm.trans
          (Equiv.prodCongr (Equiv.refl _) (orderedFinWithEndEquiv h)))) (Equiv.refl _)))) (Equiv.refl _)

theorem orderedPinRectVertices_plus (n h : ℕ) (x : OrderedRectSite n h ⊕ OrderedPinShellVertex n h) :
    (orderedPinRectVertices n h x ∈ rectPinBottom n (h+1) ∨
      orderedPinRectVertices n h x ∈ rectPinPositive n (h+1)) ↔
      ∃ p, x = Sum.inr p := by
  rcases x with ⟨x,i⟩|(⟨x,b⟩|⟨b,i⟩)
  · change ((Sum.inl (x,i.succ.castSucc) : RectPinVertex n (h+1)) ∈ _ ∨
      (Sum.inl (x,i.succ.castSucc) : RectPinVertex n (h+1)) ∈ _) ↔ _
    simp [rectPinBottom,rectPinPositive,rectPinSides,rectPinTop]
  · cases b
    · change ((Sum.inl (x,0) : RectPinVertex n (h+1)) ∈ _ ∨
        (Sum.inl (x,0) : RectPinVertex n (h+1)) ∈ _) ↔ _
      simp [rectPinBottom]
    · change ((Sum.inl (x,Fin.last (h+2)) : RectPinVertex n (h+1)) ∈ _ ∨
        (Sum.inl (x,Fin.last (h+2)) : RectPinVertex n (h+1)) ∈ _) ↔ _
      simp [rectPinTop,rectPinPositive]
  · change ((Sum.inr (b,i) : RectPinVertex n (h+1)) ∈ _ ∨
        (Sum.inr (b,i) : RectPinVertex n (h+1)) ∈ _) ↔ _
    simp [rectPinSides,rectPinPositive]

theorem orderedPinRectBonds_inner_incidence (n h : ℕ) (e : OrderedRectBond n h) :
    orderedPinRectVertices n h (.inl (orderedRectBondSrc e)) =
      rectPinSrc (orderedPinRectBonds n h (.inl (.inl e))) ∧
    orderedPinRectVertices n h (.inl (orderedRectBondDst e)) =
      rectPinDst (orderedPinRectBonds n h (.inl (.inl e))) := by
  rcases e with ⟨x,i⟩|⟨x,i⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

def orderedPinRectRow (n h : ℕ) (r : OrderedFieldRowIndex n) : OrderedRectSite n h :=
  (r.2,if r.1 then Fin.last h else 0)

theorem orderedPinRectBonds_lower_incidence (n h : ℕ) (c : Fin (n+1)) :
    orderedPinRectVertices n h (.inr (.inl (c,false))) =
      rectPinSrc (orderedPinRectBonds n h (.inl (.inr (false,c)))) ∧
    orderedPinRectVertices n h (.inl (orderedPinRectRow n h (false,c))) =
      rectPinDst (orderedPinRectBonds n h (.inl (.inr (false,c)))) :=
  ⟨rfl,rfl⟩

theorem orderedPinRectBonds_upper_incidence (n h : ℕ) (c : Fin (n+1)) :
    orderedPinRectVertices n h (.inl (orderedPinRectRow n h (true,c))) =
      rectPinSrc (orderedPinRectBonds n h (.inl (.inr (true,c)))) ∧
    orderedPinRectVertices n h (.inr (.inl (c,true))) =
      rectPinDst (orderedPinRectBonds n h (.inl (.inr (true,c)))) :=
  ⟨rfl,rfl⟩

theorem orderedPinRectBonds_strength (n h : ℕ) (K : ℝ)
    (e : (OrderedRectBond n h ⊕ OrderedFieldRowIndex n) ⊕ OrderedPinSideBond h) :
    rectCutCouplings n (h+1) K (orderedPinRectBonds n h e) =
      Sum.elim (fun _ => K) (fun _ => 0) e := by
  rcases e with (e|e)|e
  all_goals rfl

end TFIMCKG
