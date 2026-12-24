module
public import TFIMCKG.OrderedCenteredPhysicalDLRChart

/-! Exact arbitrary-offset square chart inside the actual centered
ambient square. In particular the outer wall is retained on the
ambient boundary; not re-centered onto the inner chart. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical NNReal BigOperators

structure OrderedDisplacedSquareFit (r R dx dy : ℕ) where
  left : 0<dx
  bottom : 0<dy
  right : dx+2*r<2*R
  top : dy+2*r<2*R

def orderedDisplacedDLRCore (r R dx dy : ℕ) : Site (2*R+1)→Prop :=
  orderedRectInside dx (dx+2*r) dy (dy+2*r)

def orderedDisplacedDLRVertexEquiv {r R dx dy : ℕ}
    (h : OrderedDisplacedSquareFit r R dx dy) :
    Site (2*r+1) ⊕ OrderedRectOuter (orderedDisplacedDLRCore r R dx dy) ≃ Site (2*R+1) :=
  (Equiv.sumCongr (orderedOffsetSquareEquiv h.right.le h.top.le) (Equiv.refl _)).trans
    (Equiv.sumCompl (orderedDisplacedDLRCore r R dx dy))

def orderedDisplacedDLRExit {r R dx dy : ℕ} (h : OrderedDisplacedSquareFit r R dx dy)
    (i : CriticalSquareExit r) : OrderedRectOuter (orderedDisplacedDLRCore r R dx dy) :=
  ⟨orderedOffsetExitOuter h.left h.bottom h.right h.top i,
    orderedOffsetExitOuter_not_inside _ _ _ _ i⟩

def orderedDisplacedDLREdgeEquiv {r R dx dy : ℕ} (h : OrderedDisplacedSquareFit r R dx dy) :
    (OrderedRectBond (2*r) (2*r) ⊕ OrderedRectOutsideBond
      (orderedDisplacedDLRCore r R dx dy)) ⊕ CriticalSquareExit r ≃ OrderedRectBond (2*R) (2*R) :=
  (Equiv.sumCongr (Equiv.sumCongr (orderedOffsetInsideBondEquiv h.right.le h.top.le) (Equiv.refl _))
    (orderedOffsetFaceEquiv h.left h.bottom h.right h.top)).trans
    (orderedRectSplitEdgeEquiv (orderedDisplacedDLRCore r R dx dy))

theorem orderedDisplacedDLR_incidence {r R dx dy : ℕ}
    (h : OrderedDisplacedSquareFit r R dx dy) :
    orderedIncidenceIso (orderedDisplacedDLRVertexEquiv h) (orderedDisplacedDLREdgeEquiv h)
      (orderedPhysicalSplitSrc orderedRectBondSrc
        (orderedRectOuterSrc (P:=orderedDisplacedDLRCore r R dx dy)) (criticalExitInner r))
      (orderedPhysicalSplitDst orderedRectBondDst
        (orderedRectOuterDst (P:=orderedDisplacedDLRCore r R dx dy)) (orderedDisplacedDLRExit h))
      orderedRectBondSrc orderedRectBondDst := by
  let P := orderedDisplacedDLRCore r R dx dy
  let I := orderedOffsetInsideBondEquiv (n:=2*R) (h:=2*R) (r:=r) h.right.le h.top.le
  let C := orderedOffsetFaceEquiv (n:=2*R) (h:=2*R) (r:=r) h.left h.bottom h.right h.top
  let V := orderedOffsetSquareEquiv (n:=2*R) (h:=2*R) (r:=r) h.right.le h.top.le
  let L := (Equiv.sumCompl P)
  let U := orderedRectSplitEdgeEquiv P
  unfold orderedIncidenceIso
  rintro ((e|e)|e)
  · have H := orderedOffsetInsideBond_eq h.right.le h.top.le e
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
  · have H := orderedOffsetFaceEquiv_endpoints h.left h.bottom h.right h.top e
    have hi := orderedRectSplit_incidence P (.inr (C e))
    have ht : (orderedRectMixedEndpoints (C e)).2=orderedDisplacedDLRExit h e := Subtype.ext H.2
    change (L (.inl (orderedRectMixedEndpoints (C e)).1) = orderedRectBondSrc (U (.inr (C e))) ∧
      L (.inr (orderedRectMixedEndpoints (C e)).2) = orderedRectBondDst (U (.inr (C e)))) ∨
      (L (.inl (orderedRectMixedEndpoints (C e)).1) = orderedRectBondDst (U (.inr (C e))) ∧
      L (.inr (orderedRectMixedEndpoints (C e)).2) = orderedRectBondSrc (U (.inr (C e)))) at hi
    change (L (.inl (V (criticalExitInner r e))) = orderedRectBondSrc (U (.inr (C e))) ∧
      L (.inr (orderedDisplacedDLRExit h e)) = orderedRectBondDst (U (.inr (C e)))) ∨
      (L (.inl (V (criticalExitInner r e))) = orderedRectBondDst (U (.inr (C e))) ∧
      L (.inr (orderedDisplacedDLRExit h e)) = orderedRectBondSrc (U (.inr (C e))))
    rw [show V (criticalExitInner r e)=(orderedRectMixedEndpoints (C e)).1 from H.1.symm,← ht]
    exact hi


def orderedDisplacedSquareCenter (r R dx dy : ℕ) : ℤ×ℤ :=
  (((dx+r:ℕ):ℤ)-(R:ℤ),((dy+r:ℕ):ℤ)-(R:ℤ))

theorem orderedDisplacedDLR_innerPhysical {r R dx dy : ℕ}
    (h : OrderedDisplacedSquareFit r R dx dy) (x : Site (2*r+1)) :
    orderedCenteredPhysicalSite R (orderedDisplacedDLRVertexEquiv h (.inl x)) =
      orderedCenteredPhysicalSite r x + orderedDisplacedSquareCenter r R dx dy := by
  apply Prod.ext
  · change ((dx+x.1.val : ℕ):ℤ)-(R:ℤ) =
      ((x.1.val:ℤ)-(r:ℤ)) + (((dx+r:ℕ):ℤ)-(R:ℤ))
    omega
  · change ((dy+x.2.val : ℕ):ℤ)-(R:ℤ) =
      ((x.2.val:ℤ)-(r:ℤ)) + (((dy+r:ℕ):ℤ)-(R:ℤ))
    omega

theorem orderedDisplacedDLR_exitPhysical {r R dx dy : ℕ}
    (h : OrderedDisplacedSquareFit r R dx dy) (i : CriticalSquareExit r) :
    orderedCenteredPhysicalSite R (orderedDisplacedDLRExit h i).val =
      orderedSparseCenteredExterior r i + orderedDisplacedSquareCenter r R dx dy := by
  have hl := h.left
  have hb := h.bottom
  unfold orderedDisplacedDLRExit orderedOffsetExitOuter orderedSparseCenteredExterior
  split_ifs <;> apply Prod.ext <;> simp [orderedCenteredPhysicalSite,orderedDisplacedSquareCenter] <;> omega

def orderedDisplacedDLRWallAnchor {r R dx dy : ℕ} (wall : OrderedBoxWall)
    (h : OrderedDisplacedSquareFit r R dx dy) :
    orderedBoxWallLabel R wall→OrderedRectOuter (orderedDisplacedDLRCore r R dx dy) := by
  cases wall with
  | free => exact Empty.elim
  | pin b =>
    intro j
    refine ⟨criticalExitInner R j,?_⟩
    have hj := criticalExitInner_on_boundary R j
    have hl := h.left
    have hb := h.bottom
    have hr := h.right
    have ht := h.top
    change ¬ orderedRectInside dx (dx+2*r) dy (dy+2*r) (criticalExitInner R j)
    simp only [criticalBoxBoundary] at hj
    unfold orderedRectInside
    omega

end TFIMCKG
