module
public import TFIMCKG.OrderedFKAmbientTagGeometry
public import TFIMCKG.OrderedFKWireQuotientExactCount

/-! Exact geometry at the centered halo. Before wiring, every retained
bridge is literally either an inner square edge or a crossing edge.
The two shell endpoints of every dropped edge are proved pinned. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

abbrev OrderedCenteredHaloInterior (r : ℕ) := OrderedRectBond (2*r) (2*r)
abbrev OrderedCenteredHaloCrossing (r : ℕ) := CriticalSquareExit r
abbrev OrderedCenteredHaloOuterEdges (r R : ℕ) :=
  OrderedRectOutsideBond (orderedCenteredDLRCore r R)
abbrev OrderedCenteredHaloRetention (r : ℕ) :=
  OrderedCenteredHaloInterior r ⊕ OrderedCenteredHaloCrossing r

def orderedCenteredHaloPinned (r R : ℕ) : Set (Site (2*R+1)) :=
  {v | ¬orderedCenteredDLRCore r R v}

theorem orderedCenteredHaloPinned_nonempty {r R : ℕ} (h : r<R) :
    (orderedCenteredHaloPinned r R).Nonempty := by
  let z : Site (2*R+1) := (0,0)
  refine ⟨z,?_⟩
  unfold orderedCenteredHaloPinned orderedCenteredDLRCore orderedRectInside
  change ¬ (R-r≤(0:ℕ) ∧ _)
  have H := orderedCenteredDLR_offset_pos h
  omega

theorem orderedCenteredHaloPinned_eq_outerBoundary (r : ℕ) (v : Site (2*(r+1)+1)) :
    v∈orderedCenteredHaloPinned r (r+1) ↔ criticalBoxBoundary (r+1) v := by
  unfold orderedCenteredHaloPinned orderedCenteredDLRCore orderedRectInside criticalBoxBoundary
  have hx := v.1.isLt
  have hy := v.2.isLt
  simp only [Set.mem_ofPred_eq]
  omega

def orderedCenteredHaloEdgeClass {r R : ℕ} (h : r<R) :
    (OrderedCenteredHaloRetention r⊕OrderedCenteredHaloOuterEdges r R) ≃
      OrderedRectBond (2*R) (2*R) :=
  let e := orderedCenteredDLREdgeEquiv h
  let q : (OrderedCenteredHaloRetention r⊕OrderedCenteredHaloOuterEdges r R) ≃
      ((OrderedCenteredHaloInterior r⊕OrderedCenteredHaloOuterEdges r R)⊕OrderedCenteredHaloCrossing r) :=
    { toFun := fun
        | .inl (.inl x)=>.inl (.inl x)
        | .inl (.inr x)=>.inr x
        | .inr x=>.inl (.inr x)
      invFun := fun
        | .inl (.inl x)=>.inl (.inl x)
        | .inr x=>.inl (.inr x)
        | .inl (.inr x)=>.inr x
      left_inv := fun x=>by rcases x with (x|x)|x <;> rfl
      right_inv := fun x=>by rcases x with (x|x)|x <;> rfl }
  q.trans e

theorem orderedCenteredHalo_dropped_pinned {r R : ℕ} (h : r<R)
    (e : OrderedCenteredHaloOuterEdges r R) :
    orderedRectBondSrc (orderedCenteredHaloEdgeClass h (.inr e))∈orderedCenteredHaloPinned r R ∧
    orderedRectBondDst (orderedCenteredHaloEdgeClass h (.inr e))∈orderedCenteredHaloPinned r R := by
  let v := orderedCenteredDLRVertexEquiv h
  have H := orderedCenteredDLR_incidence h (.inl (.inr e))
  have hO (x : OrderedRectOuter (orderedCenteredDLRCore r R)) :
      v (.inr x)∈orderedCenteredHaloPinned r R := x.property
  rcases H with H|H
  · exact ⟨H.1 ▸ hO (orderedRectOuterSrc e),H.2 ▸ hO (orderedRectOuterDst e)⟩
  · exact ⟨H.2 ▸ hO (orderedRectOuterDst e),H.1 ▸ hO (orderedRectOuterSrc e)⟩

def orderedCenteredHaloCollapse {r R : ℕ} (h : r<R) (v : Site (2*R+1)) : Site (2*r+1)⊕Unit :=
  (orderedCenteredDLRVertexEquiv h).symm v |>.map id (fun _=>())

theorem orderedCenteredHaloCollapse_inside {r R : ℕ} (h : r<R) (x : Site (2*r+1)) :
    orderedCenteredHaloCollapse h (orderedCenteredDLRVertexEquiv h (.inl x))=.inl x := by
  unfold orderedCenteredHaloCollapse
  rw [Equiv.symm_apply_apply]
  rfl

theorem orderedCenteredHaloCollapse_outside {r R : ℕ} (h : r<R)
    (x : OrderedRectOuter (orderedCenteredDLRCore r R)) :
    orderedCenteredHaloCollapse h (orderedCenteredDLRVertexEquiv h (.inr x))=.inr () := by
  unfold orderedCenteredHaloCollapse
  rw [Equiv.symm_apply_apply]
  rfl

theorem orderedCenteredHaloCollapse_hit_iff {r R : ℕ} (h : r<R) (v : Site (2*R+1)) :
    orderedCenteredHaloCollapse h v=.inr () ↔ v∈orderedCenteredHaloPinned r R := by
  obtain ⟨x,rfl⟩ := (orderedCenteredDLRVertexEquiv h).surjective v
  rcases x with x|x
  · rw [orderedCenteredHaloCollapse_inside]
    have hx : orderedCenteredDLRCore r R (orderedCenteredDLRVertexEquiv h (.inl x)) :=
      (orderedOffsetSquareEquiv (orderedCenteredDLR_offset_end h).le
        (orderedCenteredDLR_offset_end h).le x).property
    simp [orderedCenteredHaloPinned,hx]
  · rw [orderedCenteredHaloCollapse_outside]
    exact iff_of_true rfl x.property

/-- Orientation of bridges is not material; their actual two physical
endpoint labels (an unordered pair) are retained exactly. -/
theorem orderedCenteredHalo_crossing_tag {r R : ℕ} (h : r<R) (e : CriticalSquareExit r) :
    orderedFKCenteredRawTag R (.inl (orderedCenteredHaloEdgeClass h (.inl (.inr e)))) =
      .inl s(orderedCenteredPhysicalSite r (criticalExitInner r e),orderedSparseCenteredExterior r e) := by
  let v := orderedCenteredDLRVertexEquiv h
  have H := orderedCenteredDLR_incidence h (.inr e)
  have ho : orderedCenteredPhysicalSite R (v (.inr (orderedCenteredDLRExit h e)))=
      orderedSparseCenteredExterior r e := orderedCenteredDLR_exitPhysical h e
  have hi := orderedCenteredDLR_innerPhysical h (criticalExitInner r e)
  change Sum.inl s(orderedCenteredPhysicalSite R (orderedRectBondSrc (orderedCenteredDLREdgeEquiv h (.inr e))),
    orderedCenteredPhysicalSite R (orderedRectBondDst (orderedCenteredDLREdgeEquiv h (.inr e))))=_
  apply congrArg Sum.inl
  apply Sym2.eq_iff.mpr
  rcases H with H|H
  · exact .inl ⟨(congrArg (orderedCenteredPhysicalSite R) H.1).symm.trans hi,
      (congrArg (orderedCenteredPhysicalSite R) H.2).symm.trans ho⟩
  · exact .inr ⟨(congrArg (orderedCenteredPhysicalSite R) H.2).symm.trans ho,
      (congrArg (orderedCenteredPhysicalSite R) H.1).symm.trans hi⟩


theorem orderedCenteredHalo_retained_incidence {r R : ℕ} (h : r<R)
    (e : OrderedCenteredHaloRetention r) :
    let p := orderedCenteredHaloCollapse h
    let φ := orderedCenteredHaloEdgeClass h
    let S := ghostFieldGraphSrc (V:=Site (2*r+1)) orderedRectBondSrc (criticalExitInner r)
    let D := ghostFieldGraphDst (H:=CriticalSquareExit r) (V:=Site (2*r+1)) orderedRectBondDst
    (p (orderedRectBondSrc (φ (.inl e)))=S e ∧ p (orderedRectBondDst (φ (.inl e)))=D e) ∨
      (p (orderedRectBondSrc (φ (.inl e)))=D e ∧ p (orderedRectBondDst (φ (.inl e)))=S e) := by
  dsimp only
  let p := orderedCenteredHaloCollapse h
  cases e with
  | inl e =>
    have H := orderedCenteredDLR_incidence h (.inl (.inl e))
    rcases H with H|H
    · left
      constructor
      · exact (congrArg p H.1).symm.trans (orderedCenteredHaloCollapse_inside h _)
      · exact (congrArg p H.2).symm.trans (orderedCenteredHaloCollapse_inside h _)
    · right
      constructor
      · exact (congrArg p H.2).symm.trans (orderedCenteredHaloCollapse_inside h _)
      · exact (congrArg p H.1).symm.trans (orderedCenteredHaloCollapse_inside h _)
  | inr e =>
    have H := orderedCenteredDLR_incidence h (.inr e)
    rcases H with H|H
    · left
      constructor
      · exact (congrArg p H.1).symm.trans (orderedCenteredHaloCollapse_inside h _)
      · exact (congrArg p H.2).symm.trans (orderedCenteredHaloCollapse_outside h _)
    · right
      constructor
      · exact (congrArg p H.2).symm.trans (orderedCenteredHaloCollapse_outside h _)
      · exact (congrArg p H.1).symm.trans (orderedCenteredHaloCollapse_inside h _)

abbrev OrderedCenteredHaloMeshKept (r M : ℕ) :=
  GhostTrotterEdge (Site (2*r+1)) (OrderedCenteredHaloInterior r) (OrderedCenteredHaloCrossing r) M

abbrev OrderedCenteredHaloMeshDropped (r R M : ℕ) :=
  (OrderedCenteredHaloOuterEdges r R×Fin (M+1))⊕
    (OrderedRectOuter (orderedCenteredDLRCore r R)×Fin (M+1))

def orderedCenteredHaloMeshEdgeClass {r R : ℕ} (h : r<R) (M : ℕ) :
    (OrderedCenteredHaloMeshKept r M⊕OrderedCenteredHaloMeshDropped r R M) ≃
      GraphFKEdge (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) M where
  toFun := fun
    | .inl (.inl (.inl (e,t)))=>.inl (orderedCenteredHaloEdgeClass h (.inl (.inl e)),t)
    | .inl (.inl (.inr (x,t)))=>.inr (orderedCenteredDLRVertexEquiv h (.inl x),t)
    | .inl (.inr (e,t))=>.inl (orderedCenteredHaloEdgeClass h (.inl (.inr e)),t)
    | .inr (.inl (e,t))=>.inl (orderedCenteredHaloEdgeClass h (.inr e),t)
    | .inr (.inr (x,t))=>.inr (orderedCenteredDLRVertexEquiv h (.inr x),t)
  invFun := fun
    | .inl (e,t)=>match (orderedCenteredHaloEdgeClass h).symm e with
      | .inl (.inl e)=>.inl (.inl (.inl (e,t)))
      | .inl (.inr e)=>.inl (.inr (e,t))
      | .inr e=>.inr (.inl (e,t))
    | .inr (x,t)=>match (orderedCenteredDLRVertexEquiv h).symm x with
      | .inl x=>.inl (.inl (.inr (x,t)))
      | .inr x=>.inr (.inr (x,t))
  left_inv := by
    intro a
    rcases a with ((⟨e,t⟩|⟨x,t⟩)|⟨e,t⟩)|(⟨e,t⟩|⟨x,t⟩) <;> simp
  right_inv := by
    intro a
    rcases a with ⟨e,t⟩|⟨x,t⟩
    · obtain ⟨((e|e)|e),rfl⟩ := (orderedCenteredHaloEdgeClass h).surjective e <;> simp
    · obtain ⟨(x|x),rfl⟩ := (orderedCenteredDLRVertexEquiv h).surjective x <;> simp

def orderedCenteredHaloMeshProjection {r R : ℕ} (h : r<R) {M : ℕ}
    (z : GraphFKVertex (Site (2*R+1)) M) : GhostTrotterVertex (Site (2*r+1)) M :=
  match (orderedCenteredDLRVertexEquiv h).symm z.1 with
  | .inl x=>.inl (x,z.2)
  | .inr _=>.inr ()

theorem orderedCenteredHaloMeshProjection_inside {r R : ℕ} (h : r<R) {M : ℕ}
    (x : Site (2*r+1)) (t : Fin (M+1)) :
    orderedCenteredHaloMeshProjection h (orderedCenteredDLRVertexEquiv h (.inl x),t)=.inl (x,t) := by
  simp [orderedCenteredHaloMeshProjection]

theorem orderedCenteredHaloMeshProjection_outside {r R : ℕ} (h : r<R) {M : ℕ}
    (x : OrderedRectOuter (orderedCenteredDLRCore r R)) (t : Fin (M+1)) :
    orderedCenteredHaloMeshProjection h (orderedCenteredDLRVertexEquiv h (.inr x),t)=.inr () := by
  simp [orderedCenteredHaloMeshProjection]

theorem orderedCenteredHaloMeshProjection_hit_iff {r R : ℕ} (h : r<R) {M : ℕ}
    (z : GraphFKVertex (Site (2*R+1)) M) :
    orderedCenteredHaloMeshProjection h z=.inr () ↔ z.1∈orderedCenteredHaloPinned r R := by
  rcases z with ⟨x,t⟩
  obtain ⟨(z|z),rfl⟩ := (orderedCenteredDLRVertexEquiv h).surjective x
  · rw [orderedCenteredHaloMeshProjection_inside]
    have hl := (orderedCenteredHaloCollapse_hit_iff h (orderedCenteredDLRVertexEquiv h (.inl z)))
    rw [orderedCenteredHaloCollapse_inside] at hl
    simpa using hl
  · rw [orderedCenteredHaloMeshProjection_outside]
    exact iff_of_true rfl z.property

theorem orderedCenteredHaloMesh_dropped_pinned {r R : ℕ} (h : r<R) (M : ℕ)
    (e : OrderedCenteredHaloMeshDropped r R M) :
    let φ := orderedCenteredHaloMeshEdgeClass h M
    (graphFKSrc orderedRectBondSrc (φ (.inr e))).1∈orderedCenteredHaloPinned r R ∧
      (graphFKDst orderedRectBondDst (φ (.inr e))).1∈orderedCenteredHaloPinned r R := by
  rcases e with ⟨e,t⟩|⟨x,t⟩
  · exact orderedCenteredHalo_dropped_pinned h e
  · exact ⟨x.property,x.property⟩

theorem orderedCenteredHaloMesh_retained_strength {r R : ℕ} (h : r<R) (M : ℕ)
    (K g : ℝ) (a : OrderedCenteredHaloMeshKept r M) :
    graphFKCoupling M (fun _=>K) g (orderedCenteredHaloMeshEdgeClass h M (.inl a)) =
      ghostTrotterStrength M (fun _=>K) g (fun _=>K) a := by
  rcases a with (⟨e,t⟩|⟨x,t⟩)|⟨e,t⟩
  · rfl
  · rfl
  · change K / ((M+1:ℕ):ℝ)=K/((M:ℝ)+1)
    push_cast
    rfl


theorem orderedCenteredHaloMesh_retained_incidence {r R : ℕ} (h : r<R) (M : ℕ)
    (a : OrderedCenteredHaloMeshKept r M) :
    let φ := orderedCenteredHaloMeshEdgeClass h M
    let p := orderedCenteredHaloMeshProjection h (M:=M)
    let s := ghostTrotterSrc (V:=Site (2*r+1)) orderedRectBondSrc (criticalExitInner r)
    let d := ghostTrotterDst (V:=Site (2*r+1)) (H:=CriticalSquareExit r) orderedRectBondDst
    (p (graphFKSrc orderedRectBondSrc (φ (.inl a)))=s a ∧
      p (graphFKDst orderedRectBondDst (φ (.inl a)))=d a) ∨
      (p (graphFKSrc orderedRectBondSrc (φ (.inl a)))=d a ∧
      p (graphFKDst orderedRectBondDst (φ (.inl a)))=s a) := by
  dsimp only
  let p (t : Fin (M+1)) (v : Site (2*R+1)) := orderedCenteredHaloMeshProjection h (v,t)
  rcases a with (⟨e,t⟩|⟨x,t⟩)|⟨e,t⟩
  · have H := orderedCenteredDLR_incidence h (.inl (.inl e))
    rcases H with H|H
    · left
      exact ⟨(congrArg (p t) H.1).symm.trans (orderedCenteredHaloMeshProjection_inside h _ _),
        (congrArg (p t) H.2).symm.trans (orderedCenteredHaloMeshProjection_inside h _ _)⟩
    · right
      exact ⟨(congrArg (p t) H.2).symm.trans (orderedCenteredHaloMeshProjection_inside h _ _),
        (congrArg (p t) H.1).symm.trans (orderedCenteredHaloMeshProjection_inside h _ _)⟩
  · left
    exact ⟨orderedCenteredHaloMeshProjection_inside h _ _,orderedCenteredHaloMeshProjection_inside h _ _⟩
  · have H := orderedCenteredDLR_incidence h (.inr e)
    rcases H with H|H
    · left
      exact ⟨(congrArg (p t) H.1).symm.trans (orderedCenteredHaloMeshProjection_inside h _ _),
        (congrArg (p t) H.2).symm.trans (orderedCenteredHaloMeshProjection_outside h _ _)⟩
    · right
      exact ⟨(congrArg (p t) H.2).symm.trans (orderedCenteredHaloMeshProjection_outside h _ _),
        (congrArg (p t) H.1).symm.trans (orderedCenteredHaloMeshProjection_inside h _ _)⟩

end TFIMCKG
