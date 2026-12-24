module
public import TFIMCKG.OrderedFKHaloGhostMaskedMesh
public import TFIMCKG.OrderedBGWiredDyadicPhysicalRegistration

/-! Exact finite physical shell-to-augmented-ghost agreement on every
observable of the masked trace. Both sides are literal continuous
normalized laws, not expected cluster counts. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology BigOperators

variable {I : Type} [Fintype I]
set_option warn.classDefReducibility false
attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton
attribute [local instance] orderedHaloAugmentedTag_measurableSpace orderedHaloAugmentedTag_measurableSingleton

theorem orderedHaloShellAugmented_maskedTrace_integral_eq {r : ℕ}
    (K g : ℝ) (hK : 0≤K) (hg : 0<g) (Q : Finset ℝ)
    (hQ : ∀ t∈Q,t∈Ico (0:ℝ) 1) (x : I→Site (2*r+1)) (t : I→Q)
    (F : OrderedFKColorTrace I→ℝ) (hF : ∀ a,|F a|≤1) :
    (∫ T,F (orderedFKHaloCalibrationMask T) ∂orderedPhysicalWiredTraceLaw
      orderedRectBondSrc orderedRectBondDst (orderedCenteredHaloPinned r (r+1))
      (fun _=>K) (fun _=>hK) g hg Q
      (fun i=>(orderedCenteredDLRVertexEquiv (Nat.lt_succ_self r) (.inl (x i)),t i))) =
    ∫ T,F (orderedFKHaloCalibrationMask T) ∂orderedPhysicalWiredTraceLaw
      (ghostFieldGraphSrc orderedRectBondSrc (criticalExitInner r)) (ghostFieldGraphDst orderedRectBondDst)
      ({Sum.inr ()}:Set (Site (2*r+1)⊕Unit))
      (fun _=>K) (fun _=>hK) g hg Q (fun i=>(.inl (x i),t i)) := by
  let h := Nat.lt_succ_self r
  let R := r+1
  let N := fun _ : OrderedRectBond (2*R) (2*R)=>K
  let J := fun _ : OrderedCenteredHaloRetention r=>K
  let X := orderedCenteredHaloPinned r R
  let Y : Set (Site (2*r+1)⊕Unit) := {Sum.inr ()}
  let s := @orderedRectBondSrc (2*R) (2*R)
  let d := @orderedRectBondDst (2*R) (2*R)
  let S := ghostFieldGraphSrc orderedRectBondSrc (criticalExitInner r)
  let D := ghostFieldGraphDst (H:=CriticalSquareExit r) (V:=Site (2*r+1)) orderedRectBondDst
  let f := fun T=>F (orderedFKHaloCalibrationMask T)
  have hX := orderedPhysicalWiredTraceLaw_mesh_tendsto s d X N (fun _=>hK) g hg Q hQ
    (fun i=>(orderedCenteredDLRVertexEquiv h (.inl (x i)),t i)) f (fun _=>hF _)
  have hY := orderedPhysicalWiredTraceLaw_mesh_tendsto S D Y J (fun _=>hK) g hg Q hQ
    (fun i=>(.inl (x i),t i)) f (fun _=>hF _)
  apply tendsto_nhds_unique hX
  apply hY.congr
  intro M
  rw [orderedWiredMesh_countTilt_eq_pinnedTest,orderedWiredMesh_countTilt_eq_pinnedTest]
  let G (a : OrderedCenteredHaloMeshKept r M→Bool) := F (orderedHaloPermanentMeshTrace r M x (fun i=>(t i).val) a)
  have hJ : Sum.elim (fun _ : OrderedCenteredHaloInterior r=>K) (fun _ : CriticalSquareExit r=>K)=J := by
    funext z
    cases z <;> rfl
  have hA := orderedWiredGhostMesh_retained_normalized M orderedRectBondSrc orderedRectBondDst
    (criticalExitInner r) (fun _=>K) (fun _=>K) g G
  have hB := orderedCenteredHaloMesh_retainedLaw h M K g G
  rw [hJ] at hA
  simp only at hB
  have hSh (a : GraphFKEdge (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) M→Bool) :
      f (orderedMeshWiredTraceReadout s d X Q
        (fun i=>(orderedCenteredDLRVertexEquiv h (.inl (x i)),t i)) M a) =
      G (a∘orderedCenteredHaloMeshEdgeClass h M∘Sum.inl) :=
    congrArg F (orderedHaloShellMaskedMesh_eq_permanent h M Q x t a)
  have hAu (a : GhostExtraMeshEdge (Site (2*r+1)) (OrderedCenteredHaloInterior r) (CriticalSquareExit r) M→Bool) :
      f (orderedMeshWiredTraceReadout S D Y Q (fun i=>(.inl (x i),t i)) M a)=
      G ((ghostExtraMeshBitsEquiv M).symm a).1 :=
    congrArg F (orderedHaloAugmentedMaskedMesh_eq_permanent r M Q x t a)
  simp_rw [hSh,hAu]
  have hpinA (i : DecidablePred (fun z : GraphFKVertex (Site (2*r+1)⊕Unit) M=>z.1∈Y)) :
      @Finset.filter _ (fun z : GraphFKVertex (Site (2*r+1)⊕Unit) M=>z.1∈Y) i Finset.univ=
      graphPinColumns M (extraGraphGhostSet (Site (2*r+1))) := by
    ext z
    rcases z with ⟨z,t⟩
    simp [Y,graphPinColumns,extraGraphGhostSet,eq_comm]
  have hpinB (i : DecidablePred (fun z : GraphFKVertex (Site (2*R+1)) M=>z.1∈X)) :
      @Finset.filter _ (fun z : GraphFKVertex (Site (2*R+1)) M=>z.1∈X) i Finset.univ=
      orderedCenteredHaloMeshPinList r R M := by
    ext z
    simp [X,orderedCenteredHaloMeshPinList,orderedCenteredHaloMeshPins]
  simp only [hpinA,hpinB]
  have hBase : ∀ w, fkPinnedBondWeight (graphFKSrc S) (graphFKDst D) (graphPinColumns M (extraGraphGhostSet (Site (2*r+1)))) ∅
      (graphFKCoupling M J g) true w =
      fkPinnedBondWeight (graphFKSrc S) (graphFKDst D) ∅ (graphPinColumns M (extraGraphGhostSet (Site (2*r+1))))
        (graphFKCoupling M J g) true w := by
    intro w
    rw [fkPinnedBondWeight_plus_eq_unpinned_count,fkPinnedBondWeight_plus_eq_unpinned_count]
    simp only [Finset.coe_empty,Set.union_empty,Set.empty_union]
  simp_rw [hBase]
  refine Eq.trans ?_ (hA.trans (Eq.trans ?_ (hB.symm.trans ?_)))
  all_goals apply congrArg₂ (·/·) <;> apply Finset.sum_congr (by ext a; simp) <;> intro a _ <;> rfl

end TFIMCKG
