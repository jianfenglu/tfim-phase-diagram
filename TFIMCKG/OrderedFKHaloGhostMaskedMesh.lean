module
public import TFIMCKG.OrderedFKAugmentedGhostPathCollapse
public import TFIMCKG.OrderedFKWiredTraceTestMeshLimit

/-! Both actual pinned mesh traces evaluate the same deterministic
masked observable of the permanent-ghost graph's retained marks. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical Topology

variable {I : Type}

def orderedFKHaloCalibrationMask (T : OrderedFKColorTrace I) : OrderedFKColorTrace I :=
  (fun i j=>if T.2 i=false ∧ T.2 j=false then T.1 i j else false,T.2)

private theorem orderedFKMaskedTrace_congr_wired
    {A E : Type*} (s d : E→A) (a : E→Bool) (P : Set A) (x : I→A)
    (H : I→Prop) (C : I→I→Prop)
    (hH : ∀ i,orderedFKHitsPin s d a P (x i)↔H i)
    (hC : ∀ i j,OrderedWiredConnected s d a P (x i) (x j)↔C i j) :
    orderedFKHaloCalibrationMask (orderedFKPinnedTrace s d a P x) =
      orderedFKHaloCalibrationMask (fun i j=>decide (C i j),fun i=>decide (H i)) := by
  have hBit (i : I) : decide (orderedFKHitsPin s d a P (x i))=decide (H i) :=
    decide_eq_decide.mpr (hH i)
  apply Prod.ext
  · funext i j
    simp only [orderedFKHaloCalibrationMask,orderedFKPinnedTrace,hBit]
    split
    · rename_i h
      have hi : ¬orderedFKHitsPin s d a P (x i) := by
        intro hb
        have ht : decide (H i)=true := decide_eq_true ((hH i).mp hb)
        rw [ht] at h
        cases h.1
      apply decide_eq_decide.mpr
      exact (show fkIntrinsicConnected s d a (x i) (x j) ↔
        OrderedWiredConnected s d a P (x i) (x j) by
          simp [OrderedWiredConnected,hi]).trans (hC i j)
    · rfl
  · funext i
    exact hBit i

def orderedHaloPermanentMeshTrace (r M : ℕ) (x : I→Site (2*r+1)) (t : I→ℝ)
    (a : OrderedCenteredHaloMeshKept r M→Bool) : OrderedFKColorTrace I :=
  let s := ghostTrotterSrc (n:=M) orderedRectBondSrc (criticalExitInner r)
  let d := ghostTrotterDst (H:=CriticalSquareExit r) (V:=Site (2*r+1)) orderedRectBondDst
  let z := fun i=>Sum.inl (x i,halfOpenCircleCell M (t i))
  orderedFKHaloCalibrationMask
    (fun i j=>decide (fkIntrinsicConnected s d a (z i) (z j)),
      fun i=>decide (fkIntrinsicConnected s d a (z i) (.inr ())))

theorem orderedHaloShellMaskedMesh_eq_permanent {r R : ℕ} (h : r<R)
    (M : ℕ) (Q : Finset ℝ) (x : I→Site (2*r+1)) (t : I→Q)
    (a : GraphFKEdge (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) M→Bool) :
    orderedFKHaloCalibrationMask (orderedMeshWiredTraceReadout orderedRectBondSrc orderedRectBondDst
      (orderedCenteredHaloPinned r R) Q (fun i=>(orderedCenteredDLRVertexEquiv h (.inl (x i)),t i)) M a)=
      orderedHaloPermanentMeshTrace r M x (fun i=>(t i).val) (a∘orderedCenteredHaloMeshEdgeClass h M∘Sum.inl) := by
  let P := orderedCenteredHaloMeshPins r R M
  let z := fun i=>(orderedCenteredDLRVertexEquiv h (.inl (x i)),halfOpenCircleCell M (t i).val)
  have hH (i : I) := orderedCenteredHaloMesh_hitOuter_iff_ghost h M a (z i)
  have hC (i j : I) := orderedCenteredHaloMesh_wiredConnected_iff h M a (z i) (z j)
  simp only [z,orderedCenteredHaloMeshProjection_inside] at hH
  simp only [z,orderedCenteredHaloMeshProjection_inside] at hC
  exact orderedFKMaskedTrace_congr_wired _ _ a P z _ _ hH hC

theorem orderedHaloAugmentedMaskedMesh_eq_permanent (r M : ℕ)
    (Q : Finset ℝ) (x : I→Site (2*r+1)) (t : I→Q)
    (a : GhostExtraMeshEdge (Site (2*r+1)) (OrderedCenteredHaloInterior r) (CriticalSquareExit r) M→Bool) :
    orderedFKHaloCalibrationMask (orderedMeshWiredTraceReadout
      (ghostFieldGraphSrc orderedRectBondSrc (criticalExitInner r)) (ghostFieldGraphDst orderedRectBondDst)
      ({Sum.inr ()}:Set (Site (2*r+1)⊕Unit)) Q (fun i=>(.inl (x i),t i)) M a)=
      orderedHaloPermanentMeshTrace r M x (fun i=>(t i).val) ((ghostExtraMeshBitsEquiv M).symm a).1 := by
  let P := orderedAugmentedGhostPins (Site (2*r+1)) M
  let z : I→GraphFKVertex (Site (2*r+1)⊕Unit) M := fun i=>(.inl (x i),halfOpenCircleCell M (t i).val)
  have hH (i : I) := orderedAugmentedGhost_hit_iff orderedRectBondSrc orderedRectBondDst (criticalExitInner r) a (z i)
  have hC (i j : I) := orderedAugmentedGhost_wiredConnected_iff orderedRectBondSrc orderedRectBondDst
    (criticalExitInner r) a (z i) (z j)
  simp only [z,orderedAugmentedGhostCollapse] at hH
  simp only [z,orderedAugmentedGhostCollapse] at hC
  exact orderedFKMaskedTrace_congr_wired _ _ a P z _ _ hH hC

end TFIMCKG
