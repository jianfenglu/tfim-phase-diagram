module
public import TFIMCKG.OrderedPinnedRectGeometry

/-! Literal translation of a physical rectangle into a collared
ambient rectangle, preserving the central event and the two field rows. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {n h N H x₀ y₀ : ℕ}

def orderedRectTranslateSites (hx : x₀+n ≤ N) (hy : y₀+h ≤ H) :
    OrderedRectSite n h ↪ OrderedRectSite N H where
  toFun z :=
    (⟨x₀+z.1.val,by have := z.1.isLt; omega⟩,⟨y₀+z.2.val,by have := z.2.isLt; omega⟩)
  inj' := by
    intro a b he
    have h1 := congrArg (fun z : OrderedRectSite N H => z.1.val) he
    have h2 := congrArg (fun z : OrderedRectSite N H => z.2.val) he
    apply Prod.ext <;> apply Fin.ext <;> dsimp at * <;> omega

def orderedRectTranslateBondMap (hx : x₀+n ≤ N) (hy : y₀+h ≤ H) :
    OrderedRectBond n h → OrderedRectBond N H
  | .inl (x,y) => .inl
    (⟨x₀+x.val,by have := x.isLt; omega⟩,⟨y₀+y.val,by have := y.isLt; omega⟩)
  | .inr (x,y) => .inr
    (⟨x₀+x.val,by have := x.isLt; omega⟩,⟨y₀+y.val,by have := y.isLt; omega⟩)

def orderedRectTranslateBonds (hx : x₀+n ≤ N) (hy : y₀+h ≤ H) :
    OrderedRectBond n h ↪ OrderedRectBond N H where
  toFun := orderedRectTranslateBondMap hx hy
  inj' := by
    rintro (⟨x,y⟩|⟨x,y⟩) (⟨u,v⟩|⟨u,v⟩) he
    · have h := Sum.inl.inj he
      apply congrArg Sum.inl
      apply Prod.ext <;> apply Fin.ext
      · exact Nat.add_left_cancel (congrArg (fun z => z.1.val) h)
      · exact Nat.add_left_cancel (congrArg (fun z => z.2.val) h)
    · cases he
    · cases he
    · have h := Sum.inr.inj he
      apply congrArg Sum.inr
      apply Prod.ext <;> apply Fin.ext
      · exact Nat.add_left_cancel (congrArg (fun z => z.1.val) h)
      · exact Nat.add_left_cancel (congrArg (fun z => z.2.val) h)

theorem orderedRectTranslate_incidence (hx : x₀+n ≤ N) (hy : y₀+h ≤ H)
    (e : OrderedRectBond n h) :
    let v := orderedRectTranslateSites hx hy
    let l := orderedRectTranslateBonds hx hy
    v (orderedRectBondSrc e) = orderedRectBondSrc (l e) ∧
      v (orderedRectBondDst e) = orderedRectBondDst (l e) := by
  rcases e with ⟨u,v⟩|⟨u,v⟩
  · refine ⟨rfl,Prod.ext ?_ rfl⟩
    apply Fin.ext
    change x₀+(u.val+1) = (x₀+u.val)+1
    omega
  · refine ⟨rfl,Prod.ext rfl ?_⟩
    apply Fin.ext
    change y₀+(v.val+1) = (y₀+v.val)+1
    omega

theorem orderedRectTranslate_mask (hx : x₀+n ≤ N) (hy : y₀+h ≤ H) (p q : ℕ)
    (e : OrderedRectBond n h) :
    orderedRectStripMask x₀ (x₀+n) (y₀+p) (y₀+q) (orderedRectTranslateBonds hx hy e) =
    orderedRectStripMask 0 n p q e := by
  unfold orderedRectStripMask
  rw [← (orderedRectTranslate_incidence hx hy e).1,← (orderedRectTranslate_incidence hx hy e).2]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  let x := orderedRectBondSrc e
  let y := orderedRectBondDst e
  change ((x₀ ≤ x₀+x.1.val ∧ x₀+x.1.val ≤ x₀+n ∧ y₀+p ≤ y₀+x.2.val ∧ y₀+x.2.val ≤ y₀+q) ∧
          (x₀ ≤ x₀+y.1.val ∧ x₀+y.1.val ≤ x₀+n ∧ y₀+p ≤ y₀+y.2.val ∧ y₀+y.2.val ≤ y₀+q)) ↔
         ((0 ≤ x.1.val ∧ x.1.val ≤ n ∧ p ≤ x.2.val ∧ x.2.val ≤ q) ∧
          (0 ≤ y.1.val ∧ y.1.val ≤ n ∧ p ≤ y.2.val ∧ y.2.val ≤ q))
  omega

theorem orderedRectTranslate_active_bonds (hx : x₀+n ≤ N) (hy : y₀+h ≤ H) (p q : ℕ) (hq : q ≤ h)
    (e : OrderedRectBond N H) (he : orderedRectStripMask x₀ (x₀+n) (y₀+p) (y₀+q) e = true) :
    ∃ f, orderedRectTranslateBonds hx hy f = e := by
  have ha : orderedRectInside x₀ (x₀+n) (y₀+p) (y₀+q) (orderedRectBondSrc e) :=
    (of_decide_eq_true he : orderedRectInside _ _ _ _ (orderedRectBondSrc e) ∧
      orderedRectInside _ _ _ _ (orderedRectBondDst e)).1
  have hb : orderedRectInside x₀ (x₀+n) (y₀+p) (y₀+q) (orderedRectBondDst e) :=
    (of_decide_eq_true he : orderedRectInside _ _ _ _ (orderedRectBondSrc e) ∧
      orderedRectInside _ _ _ _ (orderedRectBondDst e)).2
  rcases e with ⟨u,v⟩|⟨u,v⟩
  · change x₀ ≤ u.val ∧ u.val ≤ x₀+n ∧ y₀+p ≤ v.val ∧ v.val ≤ y₀+q at ha
    change x₀ ≤ u.val+1 ∧ u.val+1 ≤ x₀+n ∧ y₀+p ≤ v.val ∧ v.val ≤ y₀+q at hb
    refine ⟨.inl (⟨u.val-x₀,by omega⟩,⟨v.val-y₀,by omega⟩),?_⟩
    apply congrArg Sum.inl
    apply Prod.ext <;> apply Fin.ext
    · change x₀+(u.val-x₀) = u.val
      omega
    · change y₀+(v.val-y₀) = v.val
      omega
  · change x₀ ≤ u.val ∧ u.val ≤ x₀+n ∧ y₀+p ≤ v.val ∧ v.val ≤ y₀+q at ha
    change x₀ ≤ u.val ∧ u.val ≤ x₀+n ∧ y₀+p ≤ v.val+1 ∧ v.val+1 ≤ y₀+q at hb
    refine ⟨.inr (⟨u.val-x₀,by omega⟩,⟨v.val-y₀,by omega⟩),?_⟩
    apply congrArg Sum.inr
    apply Prod.ext <;> apply Fin.ext
    · change x₀+(u.val-x₀) = u.val
      omega
    · change y₀+(v.val-y₀) = v.val
      omega

def orderedOffsetLowerRow (hy : y₀+h ≤ H) : Fin (H+1) := ⟨y₀,by omega⟩
def orderedOffsetUpperRow (hy : y₀+h ≤ H) : Fin (H+1) := ⟨y₀+h,by omega⟩

theorem orderedRectTranslate_line (hx : x₀+n ≤ N) (hy : y₀+h ≤ H) (e : OrderedFieldRowIndex n) :
    orderedRectTranslateSites hx hy (orderedPinRectRow n h e) =
      orderedTwoFieldRows hx (orderedOffsetLowerRow hy) (orderedOffsetUpperRow hy) e := by
  rcases e with ⟨b,u⟩
  cases b <;> apply Prod.ext <;> apply Fin.ext <;> rfl

end TFIMCKG
