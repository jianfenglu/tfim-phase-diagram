module
public import TFIMCKG.OrderedPinnedRectMeshChart
public import TFIMCKG.OrderedHardPinSpinChart

/-! This is the FULL hard-pin rectangle, retaining real side crossings
in addition to the upper and lower ones. The side-cut pressure chart
remains unchanged. The only omitted labels are shell temporal edges,
whose spin weights are independent of every free spin. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

abbrev OrderedHardPinRectCollar (n h : ℕ) := OrderedFieldRowIndex n ⊕ OrderedPinSideBond h

def orderedHardPinRectCollarSite (n h : ℕ) : OrderedHardPinRectCollar n h → OrderedRectSite n h
  | .inl y => orderedPinRectRow n h y
  | .inr (b,j) => (if b then Fin.last n else 0,j)

abbrev OrderedHardPinRectKept (n h M : ℕ) :=
  GhostTrotterEdge (OrderedRectSite n h) (OrderedRectBond n h) (OrderedHardPinRectCollar n h) M

abbrev OrderedHardPinRectDrop (n h M : ℕ) := OrderedPinShellVertex n h × Fin (M+1)

/-- Move the side bonds from the dropped part of the older chart to
the kept collar, without changing any original edge labels. -/
def orderedHardPinRectMeshShuffle (n h M : ℕ) : OrderedHardPinRectKept n h M ⊕ OrderedHardPinRectDrop n h M ≃
    OrderedPinRectKept n h M ⊕ OrderedPinRectDrop n h M where
  toFun
    | .inl (.inl e) => .inl (.inl e)
    | .inl (.inr (.inl b,j)) => .inl (.inr (b,j))
    | .inl (.inr (.inr b,j)) => .inr (.inl (b,j))
    | .inr z => .inr (.inr z)
  invFun
    | .inl (.inl e) => .inl (.inl e)
    | .inl (.inr (b,j)) => .inl (.inr (.inl b,j))
    | .inr (.inl (b,j)) => .inl (.inr (.inr b,j))
    | .inr (.inr z) => .inr z
  left_inv := by rintro ((_|⟨_|_,_⟩)|_) <;> rfl
  right_inv := by rintro ((_|⟨_,_⟩)|(⟨_,_⟩|_)) <;> rfl

def orderedHardPinRectMeshEdges (n h M : ℕ) :
    OrderedHardPinRectKept n h M ⊕ OrderedHardPinRectDrop n h M ≃
      GraphFKEdge (RectPinVertex n (h+1)) (RectPinEdge n (h+1)) M :=
  (orderedHardPinRectMeshShuffle n h M).trans (orderedPinRectMeshEdges n h M)

def orderedHardPinRectMeshSrc (n h M : ℕ) :
    OrderedHardPinRectKept n h M ⊕ OrderedHardPinRectDrop n h M → OrderedPinRectSplitVertex n h M :=
  orderedPinRectMeshSrc n h M ∘ orderedHardPinRectMeshShuffle n h M

def orderedHardPinRectMeshDst (n h M : ℕ) :
    OrderedHardPinRectKept n h M ⊕ OrderedHardPinRectDrop n h M → OrderedPinRectSplitVertex n h M :=
  orderedPinRectMeshDst n h M ∘ orderedHardPinRectMeshShuffle n h M

def orderedHardPinRectDropStrength (n h M : ℕ) (g : ℝ) :
    OrderedHardPinRectDrop n h M → ℝ :=
  fun _=>trotterTemporalIsing (g / ((M+1:ℕ):ℝ))

theorem orderedHardPinRectMeshStrength_eq (n h M : ℕ) (K g : ℝ)
    (e : OrderedHardPinRectKept n h M ⊕ OrderedHardPinRectDrop n h M) :
    graphFKCoupling M (fun _=>K) g (orderedHardPinRectMeshEdges n h M e) =
      Sum.elim (ghostTrotterStrength M (fun _=>K) g (fun _=>K))
        (orderedHardPinRectDropStrength n h M g) e := by
  rcases e with ((e|⟨a|b,i⟩)|z)
  · cases e <;> rfl
  · change K/((M+1:ℕ):ℝ)=K/((M:ℝ)+1)
    norm_cast
  · change K/((M+1:ℕ):ℝ)=K/((M:ℝ)+1)
    norm_cast
  · rfl

theorem orderedHardPinRectMeshDrop_pins (n h M : ℕ) (z : OrderedHardPinRectDrop n h M) :
    ∃ p q : OrderedHardPinRectDrop n h M,
      orderedHardPinRectMeshSrc n h M (.inr z)=.inr p ∧
      orderedHardPinRectMeshDst n h M (.inr z)=.inr q := by
  let v := orderedPinRectMeshVertices n h M
  refine ⟨z,(z.1,z.2+1),?_,?_⟩
  · change v.symm (v (.inr z)) = _
    exact v.symm_apply_apply _
  · change v.symm (v (.inr (z.1,z.2+1))) = _
    exact v.symm_apply_apply _

theorem orderedHardPinRectMeshCollapsedIncidence (n h M : ℕ) :
    orderedIncidenceIso (Equiv.refl _) (Equiv.refl (OrderedHardPinRectKept n h M))
      (orderedRightPinCollapse _ _ ∘ orderedHardPinRectMeshSrc n h M ∘ Sum.inl)
      (orderedRightPinCollapse _ _ ∘ orderedHardPinRectMeshDst n h M ∘ Sum.inl)
      (ghostTrotterSrc orderedRectBondSrc (orderedHardPinRectCollarSite n h))
      (ghostTrotterDst orderedRectBondDst) := by
  intro e
  rcases e with e|⟨a|a,i⟩
  · exact orderedPinRectMeshCollapsedIncidence n h M (.inl e)
  · exact orderedPinRectMeshCollapsedIncidence n h M (.inr (a,i))
  · let v := orderedPinRectMeshVertices n h M
    let c := orderedRightPinCollapse (OrderedRectSite n h × Fin (M+1)) (OrderedHardPinRectDrop n h M)
    refine Or.inr ⟨?_,?_⟩
    · change c (v.symm (v (.inr (.inr a,i))))=_
      rw [Equiv.symm_apply_apply]
      rfl
    · change c (v.symm (v (.inl (orderedHardPinRectCollarSite n h (.inr a),i))))=_
      rw [Equiv.symm_apply_apply]
      rfl

end TFIMCKG
