module
public import TFIMCKG.OrderedFKCenteredHaloWeight

/-! Pointwise path collapse on the literal centered halo. The exterior
is identified only after carrying its actual physical crossing edges.
This supplies a path/ghost comparison, not just equality of weights. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

private theorem orderedFKPathMap {V W E F : Type*}
    (s d : E→V) (u v : F→W) (a : E→Bool) (b : F→Bool) (p : V→W)
    (hEdge : ∀ e,a e=true→fkIntrinsicConnected u v b (p (s e)) (p (d e)))
    {x y : V} (h : fkIntrinsicConnected s d a x y) :
    fkIntrinsicConnected u v b (p x) (p y) := by
  induction h with
  | rel x y h =>
    obtain ⟨e,he,rfl,rfl⟩ := h
    exact hEdge e he
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact Relation.EqvGen.trans _ _ _ h₁ h₂

theorem orderedCenteredHaloMesh_wiredConnected_iff {r R : ℕ} (h : r<R) (M : ℕ)
    (a : GraphFKEdge (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) M→Bool)
    (x y : GraphFKVertex (Site (2*R+1)) M) :
    let s := graphFKSrc orderedRectBondSrc
    let d := graphFKDst orderedRectBondDst
    let u := ghostTrotterSrc (n:=M) orderedRectBondSrc (criticalExitInner r)
    let v := ghostTrotterDst (n:=M) (H:=CriticalSquareExit r) (V:=Site (2*r+1)) orderedRectBondDst
    let b := a∘orderedCenteredHaloMeshEdgeClass h M∘Sum.inl
    let p := orderedCenteredHaloMeshProjection h (M:=M)
    OrderedWiredConnected s d a (orderedCenteredHaloMeshPins r R M) x y ↔
      fkIntrinsicConnected u v b (p x) (p y) := by
  dsimp only
  let s := graphFKSrc (M:=M) (@orderedRectBondSrc (2*R) (2*R))
  let d := graphFKDst (M:=M) (@orderedRectBondDst (2*R) (2*R))
  let u := ghostTrotterSrc (n:=M) orderedRectBondSrc (criticalExitInner r)
  let v := ghostTrotterDst (n:=M) (H:=CriticalSquareExit r) (V:=Site (2*r+1)) orderedRectBondDst
  let p := orderedCenteredHaloMeshProjection h (M:=M)
  let φ := orderedCenteredHaloMeshEdgeClass h M
  let b := a∘φ∘Sum.inl
  let P := orderedCenteredHaloMeshPins r R M
  let c := orderedWireCollapse P
  let j := orderedCenteredHaloMeshIso h M
  have hc (z : GraphFKVertex (Site (2*R+1)) M) : j (c z)=p z :=
    orderedCenteredHaloMeshIso_collapse h M z
  have hinv (z : GraphFKVertex (Site (2*R+1)) M) : j.symm (p z)=c z := by
    rw [←hc,Equiv.symm_apply_apply]
  change OrderedWiredConnected s d a P x y ↔ fkIntrinsicConnected u v b (p x) (p y)
  rw [←orderedWireCollapse_connected_iff s d a P (orderedCenteredHaloMeshPins_nonempty h M)]
  constructor
  · intro H
    rw [←hc x,←hc y]
    apply orderedFKPathMap (c∘s) (c∘d) u v a b j _ H
    intro e he
    obtain ⟨(z|z),rfl⟩ := φ.surjective e
    · have hI := orderedCenteredHaloMesh_retained_incidence h M z
      dsimp only at hI
      change fkIntrinsicConnected u v b (j (c (s (φ (.inl z))))) (j (c (d (φ (.inl z)))))
      rw [hc,hc]
      rcases hI with hI|hI
      · exact Relation.EqvGen.rel _ _ ⟨z,he,hI.1.symm,hI.2.symm⟩
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨z,he,hI.2.symm,hI.1.symm⟩)
    · have hD := orderedCenteredHaloMesh_dropped_pinned h M z
      dsimp only at hD
      change fkIntrinsicConnected u v b (j (c (s (φ (.inr z))))) (j (c (d (φ (.inr z)))))
      have hpS : p (s (φ (.inr z)))=.inr () :=
        (orderedCenteredHaloMeshProjection_hit_iff h _).mpr hD.1
      have hpD : p (d (φ (.inr z)))=.inr () :=
        (orderedCenteredHaloMeshProjection_hit_iff h _).mpr hD.2
      rw [hc,hc,hpS,hpD]
      exact Relation.EqvGen.refl _
  · intro H
    change fkIntrinsicConnected (c∘s) (c∘d) a (c x) (c y)
    rw [←hinv x,←hinv y]
    apply orderedFKPathMap u v (c∘s) (c∘d) b a j.symm _ H
    intro z hz
    have hI := orderedCenteredHaloMesh_retained_incidence h M z
    dsimp only at hI
    rcases hI with hI|hI
    · have hS : p (s (φ (.inl z)))=u z := hI.1
      have hD : p (d (φ (.inl z)))=v z := hI.2
      rw [←hS,←hD,hinv,hinv]
      exact Relation.EqvGen.rel _ _ ⟨φ (.inl z),hz,rfl,rfl⟩
    · have hS : p (s (φ (.inl z)))=v z := hI.1
      have hD : p (d (φ (.inl z)))=u z := hI.2
      rw [←hD,←hS,hinv,hinv]
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ (.inl z),hz,rfl,rfl⟩)

theorem orderedCenteredHaloMesh_hitOuter_iff_ghost {r R : ℕ} (h : r<R) (M : ℕ)
    (a : GraphFKEdge (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) M→Bool)
    (x : GraphFKVertex (Site (2*R+1)) M) :
    orderedFKHitsPin (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) a
        (orderedCenteredHaloMeshPins r R M) x ↔
      fkIntrinsicConnected (ghostTrotterSrc (n:=M) orderedRectBondSrc (criticalExitInner r))
        (ghostTrotterDst (n:=M) (H:=CriticalSquareExit r) (V:=Site (2*r+1)) orderedRectBondDst)
        (a∘orderedCenteredHaloMeshEdgeClass h M∘Sum.inl) (orderedCenteredHaloMeshProjection h x) (.inr ()) := by
  obtain ⟨y,hy⟩ := orderedCenteredHaloMeshPins_nonempty h M
  have hpy : orderedCenteredHaloMeshProjection h y=.inr () :=
    (orderedCenteredHaloMeshProjection_hit_iff h y).mpr hy
  rw [orderedFKHitsPin_iff_wired_anchor _ _ _ _ x y hy]
  exact (orderedCenteredHaloMesh_wiredConnected_iff h M a x y).trans (by rw [hpy])

end TFIMCKG
