module
public import TFIMCKG.OrderedFKAmbientHaloMovingHitLimit
public import TFIMCKG.OrderedFKWindowMixedWordWiredLimit

/-! The real fixed-window wired pair is intrinsic local connectivity
or both endpoints reaching whole boundary rods. The first-exit upper
comparison is valid on simple decoded local marks, without any
probabilistic coupling between volumes. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology
set_option warn.classDefReducibility false
attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

theorem orderedFKAmbientIntrinsicPair_eventually_faithful (R : ℕ)
    (p q : OrderedContinuumFKPoint) (x y : Site (2*R+1))
    (hx : orderedCenteredPhysicalSite R x=p.1) (hy : orderedCenteredPhysicalSite R y=q.1)
    (C : OrderedFKAmbientDyadicCode) (hC : OrderedFKAmbientSimpleDecoded C) :
    ∀ᶠ n : ℕ in atTop,
      fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedFKAmbientHaloMeshBits R n C)
        (x,halfOpenCircleCell (orderedFKDyadicMeshSize n) p.2.val)
        (y,halfOpenCircleCell (orderedFKDyadicMeshSize n) q.2.val) ↔
      C∈orderedFKAmbientInsideConnection R p q := by
  let f := orderedFKCenteredTag R
  let Q : Finset ℝ := {p.2.val,q.2.val}
  let S : Finset Unit := Finset.univ
  let AP : CircleGraphQuery (Site (2*R+1)) Q := (x,⟨p.2.val,by simp [Q]⟩)
  let AQ : CircleGraphQuery (Site (2*R+1)) Q := (y,⟨q.2.val,by simp [Q]⟩)
  let A : Unit→OrderedFKWindowAtom (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) Q :=
    fun _=>.pair AP AQ
  have hQ (v : ℝ) (hv : v∈Q) : v∈Set.Ico (0:ℝ) 1 := by
    have he : v=p.2.val ∨ v=q.2.val := by simpa [Q] using hv
    rcases he with he|he
    · exact he.symm ▸ p.2.property
    · exact he.symm ▸ q.2.property
  have hf (u : OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)) :
      orderedFKAmbientIsDeath (f u)=orderedFKTagIsDeath u := by cases u <;> rfl
  obtain ⟨w,hw⟩ := orderedFKWindowDecodedSample_exists C hC f
  have hW (j : Fin w.1) : (w.2 j).2∈Set.Ico (0:ℝ) 1 :=
    orderedFKDecodedTime_mem_unit ((hw (w.2 j)).1 ⟨j,rfl⟩)
  have hmesh : Tendsto orderedFKDyadicMeshSize atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+1)] with n hn
    have h : n<2^n := n.lt_two_pow_self
    unfold orderedFKDyadicMeshSize
    omega
  have hh := hmesh.eventually (orderedFKWindowJoint_stable_under_supported_marks
    orderedRectBondSrc orderedRectBondDst w Q hW hQ S A)
  have hE := orderedFKWindowJoint_eventual_supported_sample
    orderedRectBondSrc orderedRectBondDst w Q hW hQ S A
  have hCw := orderedFKWindowDecodedSample_code_eq C hC f hf w hw
  have hP : C∈orderedFKAmbientInsideConnection R p q ↔
      orderedFKWindowJoint_circle orderedRectBondSrc orderedRectBondDst Q S A w := by
    rw [orderedFKAmbientInsideConnection_eq_registered R p q x y hx hy]
    change orderedFKDyadicCodeEventuallyConnected _ _ (orderedFKDyadicRestrict f C) _ _ _ _ ↔ _
    rw [hCw]
    simpa [orderedFKWindowJoint_eventual,orderedFKWindowJoint_dyadic,orderedFKWindowJoint_mesh,
      orderedFKWindowAtom_mesh,meshCircleQueries,orderedFKDyadicCodeEventuallyConnected,S,A,AP,AQ] using hE
  filter_upwards [hh] with n hn
  have he := hn.trans hP.symm
  unfold orderedFKAmbientHaloMeshBits
  change fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
    (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict f C) n) _ _ ↔ _
  rw [hCw,orderedFKDyadicCodeMeshOpen_physical w hW]
  simpa [orderedFKWindowJoint_mesh,orderedFKWindowAtom_mesh,meshCircleQueries,S,A,AP,AQ] using he

def orderedFKAmbientHaloUpperPair (r : ℕ) (p q : OrderedContinuumFKPoint)
    (x y : Site (2*r+1)) : Set OrderedFKAmbientDyadicCode :=
  orderedFKAmbientInsideConnection (r+1) p q ∪
    (orderedFKAmbientHaloFixedHit r x p.2.val ∩ orderedFKAmbientHaloFixedHit r y q.2.val)

theorem orderedFKAmbientHaloUpperPair_measurable (r : ℕ) (p q : OrderedContinuumFKPoint)
    (x y : Site (2*r+1)) : MeasurableSet (orderedFKAmbientHaloUpperPair r p q x y) :=
  (orderedFKAmbientInsideConnection_measurable _ _ _).union
    ((orderedFKAmbientHaloFixedHit_measurable _ _ _).inter (orderedFKAmbientHaloFixedHit_measurable _ _ _))

theorem orderedFKAmbientHaloUpperPair_of_largerIntrinsic {r m : ℕ} (hrm : r≤m)
    (p q : OrderedContinuumFKPoint) (x y : Site (2*r+1))
    (hx : orderedCenteredPhysicalSite r x=p.1) (hy : orderedCenteredPhysicalSite r y=q.1)
    (C : OrderedFKAmbientDyadicCode) (hC : OrderedFKAmbientSimpleDecoded C)
    (hc : C∈orderedFKAmbientInsideConnection (m+1) p q) :
    C∈orderedFKAmbientHaloUpperPair r p q x y := by
  let hr := Nat.lt_succ_self r
  let hm := Nat.lt_succ_self m
  let h := hrm.trans_lt hm
  let X := orderedCenteredDLRVertexEquiv hr (.inl x)
  let Y := orderedCenteredDLRVertexEquiv hr (.inl y)
  let U := orderedCenteredDLRVertexEquiv h (.inl x)
  let V := orderedCenteredDLRVertexEquiv h (.inl y)
  have hX : orderedCenteredPhysicalSite (r+1) X=p.1 :=
    (orderedCenteredDLR_innerPhysical hr x).trans hx
  have hY : orderedCenteredPhysicalSite (r+1) Y=q.1 :=
    (orderedCenteredDLR_innerPhysical hr y).trans hy
  have hU : orderedCenteredPhysicalSite (m+1) U=p.1 :=
    (orderedCenteredDLR_innerPhysical h x).trans hx
  have hV : orderedCenteredPhysicalSite (m+1) V=q.1 :=
    (orderedCenteredDLR_innerPhysical h y).trans hy
  let Q : Finset ℝ := {p.2.val,q.2.val}
  have hQ (w : ℝ) (hw : w∈Q) : w∈Set.Ico (0:ℝ) 1 := by
    have he : w=p.2.val ∨ w=q.2.val := by simpa [Q] using hw
    exact he.elim (fun h=>h.symm ▸ p.2.property) (fun h=>h.symm ▸ q.2.property)
  let A : CircleGraphQuery (Site (2*(r+1)+1)) Q := (X,⟨p.2.val,by simp [Q]⟩)
  let B : CircleGraphQuery (Site (2*(r+1)+1)) Q := (Y,⟨q.2.val,by simp [Q]⟩)
  let f := orderedFKCenteredTag (r+1)
  let P := orderedCenteredHaloPinned r (r+1)
  have hf (z : OrderedRectBond (2*(r+1)) (2*(r+1))⊕Site (2*(r+1)+1)) :
      orderedFKAmbientIsDeath (f z)=orderedFKTagIsDeath z := by cases z <;> rfl
  have hP := orderedFKAmbientIntrinsicPair_eventually_faithful (r+1) p q X Y hX hY C hC
  have hA := orderedFKWindowPointColumn_dyadic_eventually_faithful orderedRectBondSrc orderedRectBondDst
    P Q hQ A f hf C hC
  have hB := orderedFKWindowPointColumn_dyadic_eventually_faithful orderedRectBondSrc orderedRectBondDst
    P Q hQ B f hf C hC
  rw [orderedFKAmbientInsideConnection_eq_registered (m+1) p q U V hU hV] at hc
  change orderedFKDyadicCodeEventuallyConnected orderedRectBondSrc orderedRectBondDst
    (orderedFKDyadicRestrict (orderedFKCenteredTag (m+1)) C) U V p.2.val q.2.val at hc
  have H := hc.mono (fun n hn=>orderedFKAmbientHaloMesh_largeIntrinsic_le_smallWired h n C x y p.2.val q.2.val hn)
  change C∈orderedFKAmbientInsideConnection (r+1) p q ∨
    (C∈orderedFKAmbientHaloFixedHit r x p.2.val ∧ C∈orderedFKAmbientHaloFixedHit r y q.2.val)
  apply (orderedFKWindowPointColumn_wiredUpper_of_stable hP hA hB).mp
  exact H

end TFIMCKG
