module
public import TFIMCKG.OrderedOffsetHardRectCollar
public import TFIMCKG.OrderedCenteredPhysicalDLRChart

/-! Arbitrary lower-coupling hard-pin rectangles have an exact physical
split in centered ambient boxes, with a fixed literal collar. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedHardRectDLRCore (n h R : ℕ) : Site (2*R+1)→Prop :=
  orderedRectInside R (R+n) (R+1) (R+1+h)

structure OrderedHardRectFits (n h R : ℕ) : Prop where
  positive : 0<R
  horizontal : R+n<2*R
  vertical : R+1+h<2*R

theorem orderedHardRectFits_of_lt {n h R : ℕ} (hx : n<R) (hy : h+1<R) :
    OrderedHardRectFits n h R := ⟨by omega,by omega,by omega⟩

def orderedHardRectDLRVertexEquiv {n h R : ℕ} (fit : OrderedHardRectFits n h R) :
    OrderedRectSite n h ⊕ OrderedRectOuter (orderedHardRectDLRCore n h R) ≃ Site (2*R+1) :=
  (Equiv.sumCongr (orderedOffsetRectEquiv fit.horizontal.le fit.vertical.le) (Equiv.refl _)).trans
    (Equiv.sumCompl (orderedHardRectDLRCore n h R))

def orderedHardRectDLRExit {n h R : ℕ} (fit : OrderedHardRectFits n h R) (i : OrderedHardPinRectCollar n h) :
    OrderedRectOuter (orderedHardRectDLRCore n h R) :=
  ⟨orderedOffsetHardRectOuter fit.positive (Nat.zero_lt_succ R)
    fit.horizontal fit.vertical i,
    orderedOffsetHardRectOuter_outside _ _ _ _ i⟩

def orderedHardRectDLREdgeEquiv {n h R : ℕ} (fit : OrderedHardRectFits n h R) :
    (OrderedRectBond n h ⊕ OrderedRectOutsideBond (orderedHardRectDLRCore n h R)) ⊕
      OrderedHardPinRectCollar n h ≃ OrderedRectBond (2*R) (2*R) :=
  (Equiv.sumCongr (Equiv.sumCongr (orderedOffsetRectInsideBondEquiv
    fit.horizontal.le fit.vertical.le) (Equiv.refl _))
    (orderedOffsetHardRectFaceEquiv fit.positive (Nat.zero_lt_succ R)
      fit.horizontal fit.vertical)).trans
    (orderedRectSplitEdgeEquiv (orderedHardRectDLRCore n h R))

theorem orderedHardRectDLR_incidence {n h R : ℕ} (fit : OrderedHardRectFits n h R) :
    orderedIncidenceIso (orderedHardRectDLRVertexEquiv fit) (orderedHardRectDLREdgeEquiv fit)
      (orderedPhysicalSplitSrc orderedRectBondSrc
        (orderedRectOuterSrc (P:=orderedHardRectDLRCore n h R)) (orderedHardPinRectCollarSite n h))
      (orderedPhysicalSplitDst orderedRectBondDst
        (orderedRectOuterDst (P:=orderedHardRectDLRCore n h R)) (orderedHardRectDLRExit fit))
      orderedRectBondSrc orderedRectBondDst := by
  let P := orderedHardRectDLRCore n h R
  let I := orderedOffsetRectInsideBondEquiv (n:=2*R) (h:=2*R) (nx:=n) (ny:=h) fit.horizontal.le fit.vertical.le
  let C := orderedOffsetHardRectFaceEquiv (N:=2*R) (H:=2*R) (n:=n) (h:=h) fit.positive (Nat.zero_lt_succ R) fit.horizontal fit.vertical
  let V := orderedOffsetRectEquiv (n:=2*R) (h:=2*R) (nx:=n) (ny:=h) fit.horizontal.le fit.vertical.le
  let L := (Equiv.sumCompl P)
  let U := orderedRectSplitEdgeEquiv P
  unfold orderedIncidenceIso
  rintro ((e|e)|e)
  · have H := orderedOffsetRectInsideBond_eq fit.horizontal.le fit.vertical.le e
    have hi := orderedRectSplit_incidence P (.inl (.inl (I e)))
    change (L (.inl (orderedRectInnerSrc (I e))) = orderedRectBondSrc (U (.inl (.inl (I e)))) ∧
      L (.inl (orderedRectInnerDst (I e))) = orderedRectBondDst (U (.inl (.inl (I e))))) ∨
      (L (.inl (orderedRectInnerSrc (I e))) = orderedRectBondDst (U (.inl (.inl (I e)))) ∧
      L (.inl (orderedRectInnerDst (I e))) = orderedRectBondSrc (U (.inl (.inl (I e))))) at hi
    change (L (.inl (V (orderedRectBondSrc e))) = orderedRectBondSrc (U (.inl (.inl (I e)))) ∧
      L (.inl (V (orderedRectBondDst e))) = orderedRectBondDst (U (.inl (.inl (I e))))) ∨
      (L (.inl (V (orderedRectBondSrc e))) = orderedRectBondDst (U (.inl (.inl (I e)))) ∧
      L (.inl (V (orderedRectBondDst e))) = orderedRectBondSrc (U (.inl (.inl (I e)))))
    rw [show V (orderedRectBondSrc e)=orderedRectInnerSrc (I e) from H.1.symm,
      show V (orderedRectBondDst e)=orderedRectInnerDst (I e) from H.2.symm]
    exact hi
  · exact orderedRectSplit_incidence P (.inl (.inr e))
  · have H := orderedOffsetHardRectFaceEquiv_endpoints fit.positive (Nat.zero_lt_succ R) fit.horizontal fit.vertical e
    have hi := orderedRectSplit_incidence P (.inr (C e))
    have ht : (orderedRectMixedEndpoints (C e)).2=orderedHardRectDLRExit fit e := Subtype.ext H.2
    change (L (.inl (orderedRectMixedEndpoints (C e)).1) = orderedRectBondSrc (U (.inr (C e))) ∧
      L (.inr (orderedRectMixedEndpoints (C e)).2) = orderedRectBondDst (U (.inr (C e)))) ∨
      (L (.inl (orderedRectMixedEndpoints (C e)).1) = orderedRectBondDst (U (.inr (C e))) ∧
      L (.inr (orderedRectMixedEndpoints (C e)).2) = orderedRectBondSrc (U (.inr (C e)))) at hi
    change (L (.inl (V (orderedHardPinRectCollarSite n h e))) = orderedRectBondSrc (U (.inr (C e))) ∧
      L (.inr (orderedHardRectDLRExit fit e)) = orderedRectBondDst (U (.inr (C e)))) ∨
      (L (.inl (V (orderedHardPinRectCollarSite n h e))) = orderedRectBondDst (U (.inr (C e))) ∧
      L (.inr (orderedHardRectDLRExit fit e)) = orderedRectBondSrc (U (.inr (C e))))
    rw [show V (orderedHardPinRectCollarSite n h e)=(orderedRectMixedEndpoints (C e)).1 from H.1.symm,← ht]
    exact hi


def orderedHardRectInnerPhysical {n h : ℕ} (x : OrderedRectSite n h) : ℤ×ℤ :=
  ((x.1.val:ℤ),(x.2.val:ℤ)+1)


theorem orderedHardRectInnerPhysical_pinVertex (n h : ℕ) (x : OrderedRectSite n h) :
    orderedHardRectInnerPhysical x =
      orderedRectPinPhysicalSite n (h+1) (orderedPinRectVertices n h (.inl x)) := by
  apply Prod.ext
  · rfl
  · change (x.2.val:ℤ)+1 = ((x.2.val+1:ℕ):ℤ)
    push_cast; rfl

theorem orderedHardRectInnerPhysical_range (n h : ℕ) :
    Set.range (orderedHardRectInnerPhysical (n:=n) (h:=h))=orderedRectPlusDomain n (h+1) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    have hx := x.1.isLt
    have hy := x.2.isLt
    change 0≤(x.1.val:ℤ) ∧ (x.1.val:ℤ)≤n ∧ 1≤(x.2.val:ℤ)+1 ∧ (x.2.val:ℤ)+1≤↑(h+1)
    omega
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    let x : OrderedRectSite n h := (⟨z.1.toNat,by omega⟩,⟨(z.2-1).toNat,by omega⟩)
    refine ⟨x,Prod.ext ?_ ?_⟩
    · exact Int.toNat_of_nonneg h₁
    · change ((z.2-1).toNat:ℤ)+1=z.2
      rw [Int.toNat_of_nonneg (by omega : 0≤z.2-1)]
      omega

theorem orderedHardRectDLR_innerPhysical {n h R : ℕ} (fit : OrderedHardRectFits n h R)
    (x : OrderedRectSite n h) :
    orderedCenteredPhysicalSite R (orderedHardRectDLRVertexEquiv fit (.inl x)) =
      orderedHardRectInnerPhysical x := by
  apply Prod.ext
  · change ((R+x.1.val:ℕ):ℤ)-(R:ℤ) = (x.1.val:ℤ)
    omega
  · change ((R+1+x.2.val:ℕ):ℤ)-(R:ℤ) = (x.2.val:ℤ)+1
    omega

theorem orderedHardRectDLR_exitPhysical {n h R : ℕ} (fit : OrderedHardRectFits n h R)
    (j : OrderedHardPinRectCollar n h) :
    orderedCenteredPhysicalSite R (orderedHardRectDLRExit fit j).val =
      orderedHardPinRectOuter n h j := by
  have hR := fit.positive
  rcases j with ⟨b,i⟩|⟨b,i⟩ <;> cases b <;>
    apply Prod.ext <;> simp [orderedCenteredPhysicalSite,orderedHardRectDLRExit,
      orderedOffsetHardRectOuter,orderedHardPinRectOuter] <;> omega

def orderedHardRectDLRWallAnchor {n h R : ℕ} (wall : OrderedBoxWall)
    (fit : OrderedHardRectFits n h R) :
    orderedBoxWallLabel R wall→OrderedRectOuter (orderedHardRectDLRCore n h R) := by
  cases wall with
  | free => exact Empty.elim
  | pin b =>
    intro j
    refine ⟨criticalExitInner R j,?_⟩
    have hj := criticalExitInner_on_boundary R j
    have hf := fit.positive
    have hx := fit.horizontal
    have hy := fit.vertical
    simp only [criticalBoxBoundary] at hj
    unfold orderedHardRectDLRCore orderedRectInside
    omega

end TFIMCKG
