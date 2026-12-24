module
public import TFIMCKG.OrderedRationalGibbsTransport
public import TFIMCKG.OrderedRectCanonicalSquare
public import TFIMCKG.OrderedSparseActualSignedDLR

/-! The same canonical inner square and exterior collar sit inside every
larger centered physical box. Every ambient bond is classified exactly,
and real outer-wall fields touch only the exterior of the fixed box. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical NNReal BigOperators

def orderedCenteredPhysicalSite (R : ℕ) (x : Site (2*R+1)) : ℤ×ℤ :=
  ((x.1.val:ℤ)-(R:ℤ),(x.2.val:ℤ)-(R:ℤ))

theorem orderedCenteredPhysicalSite_inj (R : ℕ) : Function.Injective (orderedCenteredPhysicalSite R) := by
  intro x y h
  apply Prod.ext <;> apply Fin.ext
  · have h₁ := congrArg Prod.fst h
    simp only [orderedCenteredPhysicalSite,sub_left_inj] at h₁
    exact_mod_cast h₁
  · have h₂ := congrArg Prod.snd h
    simp only [orderedCenteredPhysicalSite,sub_left_inj] at h₂
    exact_mod_cast h₂

def orderedCenteredDLRCore (r R : ℕ) : Site (2*R+1)→Prop :=
  orderedRectInside (R-r) (R-r+2*r) (R-r) (R-r+2*r)

theorem orderedCenteredDLR_offset_pos {r R : ℕ} (h : r<R) : 0<R-r := by omega
theorem orderedCenteredDLR_offset_end {r R : ℕ} (h : r<R) : R-r+2*r<2*R := by omega

def orderedCenteredDLRVertexEquiv {r R : ℕ} (h : r<R) :
    Site (2*r+1) ⊕ OrderedRectOuter (orderedCenteredDLRCore r R) ≃ Site (2*R+1) :=
  (Equiv.sumCongr (orderedOffsetSquareEquiv (orderedCenteredDLR_offset_end h).le
    (orderedCenteredDLR_offset_end h).le) (Equiv.refl _)).trans
    (Equiv.sumCompl (orderedCenteredDLRCore r R))

def orderedCenteredDLRExit {r R : ℕ} (h : r<R) (i : CriticalSquareExit r) :
    OrderedRectOuter (orderedCenteredDLRCore r R) :=
  ⟨orderedOffsetExitOuter (orderedCenteredDLR_offset_pos h) (orderedCenteredDLR_offset_pos h)
    (orderedCenteredDLR_offset_end h) (orderedCenteredDLR_offset_end h) i,
    orderedOffsetExitOuter_not_inside _ _ _ _ i⟩

def orderedCenteredDLREdgeEquiv {r R : ℕ} (h : r<R) :
    (OrderedRectBond (2*r) (2*r) ⊕ OrderedRectOutsideBond (orderedCenteredDLRCore r R)) ⊕
      CriticalSquareExit r ≃ OrderedRectBond (2*R) (2*R) :=
  (Equiv.sumCongr (Equiv.sumCongr (orderedOffsetInsideBondEquiv
    (orderedCenteredDLR_offset_end h).le (orderedCenteredDLR_offset_end h).le) (Equiv.refl _))
    (orderedOffsetFaceEquiv (orderedCenteredDLR_offset_pos h) (orderedCenteredDLR_offset_pos h)
      (orderedCenteredDLR_offset_end h) (orderedCenteredDLR_offset_end h))).trans
    (orderedRectSplitEdgeEquiv (orderedCenteredDLRCore r R))

theorem orderedCenteredDLR_incidence {r R : ℕ} (h : r<R) :
    orderedIncidenceIso (orderedCenteredDLRVertexEquiv h) (orderedCenteredDLREdgeEquiv h)
      (orderedPhysicalSplitSrc orderedRectBondSrc
        (orderedRectOuterSrc (P:=orderedCenteredDLRCore r R)) (criticalExitInner r))
      (orderedPhysicalSplitDst orderedRectBondDst
        (orderedRectOuterDst (P:=orderedCenteredDLRCore r R)) (orderedCenteredDLRExit h))
      orderedRectBondSrc orderedRectBondDst := by
  let P := orderedCenteredDLRCore r R
  let hl := orderedCenteredDLR_offset_pos h
  let hr := orderedCenteredDLR_offset_end h
  let I := orderedOffsetInsideBondEquiv (n:=2*R) (h:=2*R) (r:=r) hr.le hr.le
  let C := orderedOffsetFaceEquiv (n:=2*R) (h:=2*R) (r:=r) hl hl hr hr
  let V := orderedOffsetSquareEquiv (n:=2*R) (h:=2*R) (r:=r) hr.le hr.le
  let L := (Equiv.sumCompl P)
  let U := orderedRectSplitEdgeEquiv P
  unfold orderedIncidenceIso
  rintro ((e|e)|e)
  · have H := orderedOffsetInsideBond_eq hr.le hr.le e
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
  · have H := orderedOffsetFaceEquiv_endpoints hl hl hr hr e
    have hi := orderedRectSplit_incidence P (.inr (C e))
    have ht : (orderedRectMixedEndpoints (C e)).2=orderedCenteredDLRExit h e := Subtype.ext H.2
    change (L (.inl (orderedRectMixedEndpoints (C e)).1) = orderedRectBondSrc (U (.inr (C e))) ∧
      L (.inr (orderedRectMixedEndpoints (C e)).2) = orderedRectBondDst (U (.inr (C e)))) ∨
      (L (.inl (orderedRectMixedEndpoints (C e)).1) = orderedRectBondDst (U (.inr (C e))) ∧
      L (.inr (orderedRectMixedEndpoints (C e)).2) = orderedRectBondSrc (U (.inr (C e)))) at hi
    change (L (.inl (V (criticalExitInner r e))) = orderedRectBondSrc (U (.inr (C e))) ∧
      L (.inr (orderedCenteredDLRExit h e)) = orderedRectBondDst (U (.inr (C e)))) ∨
      (L (.inl (V (criticalExitInner r e))) = orderedRectBondDst (U (.inr (C e))) ∧
      L (.inr (orderedCenteredDLRExit h e)) = orderedRectBondSrc (U (.inr (C e))))
    rw [show V (criticalExitInner r e)=(orderedRectMixedEndpoints (C e)).1 from H.1.symm,← ht]
    exact hi

theorem orderedCenteredDLR_innerPhysical {r R : ℕ} (h : r<R) (x : Site (2*r+1)) :
    orderedCenteredPhysicalSite R (orderedCenteredDLRVertexEquiv h (.inl x)) =
      orderedCenteredPhysicalSite r x := by
  apply Prod.ext
  · change ((R-r+x.1.val : ℕ):ℤ)-(R:ℤ) = (x.1.val:ℤ)-(r:ℤ)
    omega
  · change ((R-r+x.2.val : ℕ):ℤ)-(R:ℤ) = (x.2.val:ℤ)-(r:ℤ)
    omega

theorem orderedCenteredDLR_exitPhysical {r R : ℕ} (h : r<R) (i : CriticalSquareExit r) :
    orderedCenteredPhysicalSite R (orderedCenteredDLRExit h i).val =
      orderedSparseCenteredExterior r i := by
  unfold orderedCenteredDLRExit orderedOffsetExitOuter orderedSparseCenteredExterior
  split_ifs <;> apply Prod.ext <;> simp [orderedCenteredPhysicalSite] <;> omega

inductive OrderedBoxWall where
  | free
  | pin (sign : Bool)

def orderedBoxWallLabel (R : ℕ) : OrderedBoxWall→Type
  | .free => Empty
  | .pin _ => CriticalSquareExit R

instance (R : ℕ) (wall : OrderedBoxWall) : Fintype (orderedBoxWallLabel R wall) := by
  cases wall <;> unfold orderedBoxWallLabel <;> infer_instance

def orderedBoxWallFixedPath (R : ℕ) (wall : OrderedBoxWall) :
    orderedBoxWallLabel R wall→ℝ→Bool := by
  cases wall with
  | free => exact Empty.elim
  | pin b => exact fun _ _=>b

theorem orderedBoxWallFixedPath_finiteJump (R : ℕ) (wall : OrderedBoxWall)
    (i : orderedBoxWallLabel R wall) :
    OrderedFiniteJump (fun t=>spin (orderedBoxWallFixedPath R wall i t)) := by
  cases wall with
  | free => exact Empty.elim i
  | pin b => exact orderedFiniteJump_const (spin b)

def orderedCenteredDLRWallAnchor {r R : ℕ} (wall : OrderedBoxWall) (h : r<R) :
    orderedBoxWallLabel R wall→OrderedRectOuter (orderedCenteredDLRCore r R) := by
  cases wall with
  | free => exact Empty.elim
  | pin b =>
    intro j
    refine ⟨criticalExitInner R j,?_⟩
    have hj := criticalExitInner_on_boundary R j
    change ¬ orderedRectInside (R-r) (R-r+2*r) (R-r) (R-r+2*r) (criticalExitInner R j)
    simp only [criticalBoxBoundary] at hj
    unfold orderedRectInside
    omega

end TFIMCKG
