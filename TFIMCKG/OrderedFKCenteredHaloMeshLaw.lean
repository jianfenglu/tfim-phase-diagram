module
public import TFIMCKG.OrderedFKCenteredHaloWeight
public import TFIMCKG.OrderedFKPinnedGeneralDummyMarginal
public import TFIMCKG.OrderedGhostBoundary

/-! Every bounded or unbounded finite test of retained shell mesh
marks agrees with the native permanent-ghost mesh. This is a local
probability registration, not an ancillary Ising spin comparison. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedFKPlusPinnedBondWeight_reindex {V E F : Type*}
    [Fintype V] [Fintype E] [Fintype F] (e : E≃F) (s d : F→V)
    (P : Finset V) (J : F→ℝ) (a : E→Bool) :
    fkPinnedBondWeight (s∘e) (d∘e) P ∅ (J∘e) true a =
      fkPinnedBondWeight s d P ∅ J true (fkReindexBits e a) := by
  have hC : fkClusterSetoid (s∘e) (d∘e) a = fkClusterSetoid s d (fkReindexBits e a) := by
    ext x y
    exact fkIntrinsicConnected_reindex e s d a
  have hK : Nat.card (fkUnpinnedCluster (s∘e) (d∘e) a (P:Set V)) =
      Nat.card (fkUnpinnedCluster s d (fkReindexBits e a) (P:Set V)) := by
    unfold fkUnpinnedCluster
    rw [hC]
  have hB : fkBondWeight (J∘e) a=fkBondWeight J (fkReindexBits e a) := by
    unfold fkBondWeight
    apply Fintype.prod_equiv e
    intro f
    simp [fkReindexBits]
  rw [fkPinnedBondWeight_plus_eq_unpinned_count,fkPinnedBondWeight_plus_eq_unpinned_count]
  simp only [Finset.coe_empty,Set.union_empty,hK,hB]

def orderedCenteredHaloMeshPinList (r R M : ℕ) :
    Finset (GraphFKVertex (Site (2*R+1)) M) :=
  Finset.univ.filter (fun z=>z∈orderedCenteredHaloMeshPins r R M)

theorem orderedCenteredHaloMeshPinList_coe (r R M : ℕ) :
    (orderedCenteredHaloMeshPinList r R M:Set (GraphFKVertex (Site (2*R+1)) M)) =
      orderedCenteredHaloMeshPins r R M := by
  ext x
  simp [orderedCenteredHaloMeshPinList]

theorem orderedCenteredHaloMesh_raw_retainedSum {r R : ℕ} (h : r<R) (M : ℕ) (K g : ℝ)
    (F : (OrderedCenteredHaloMeshKept r M→Bool)→ℝ) :
    let e := orderedCenteredHaloMeshEdgeClass h M
    let P := orderedCenteredHaloMeshPinList r R M
    (∑ w : GraphFKEdge (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) M→Bool,
      fkPinnedBondWeight (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        P ∅ (graphFKCoupling M (fun _=>K) g) true w*F (w∘e∘Sum.inl)) =
      ∑ a : OrderedCenteredHaloMeshKept r M→Bool,
        ghostPermanentPlusWeight M orderedRectBondSrc orderedRectBondDst (criticalExitInner r)
          (fun _=>K) (fun _=>K) g a*F a := by
  dsimp only
  let e := orderedCenteredHaloMeshEdgeClass h M
  let P := orderedCenteredHaloMeshPinList r R M
  let s := graphFKSrc (M:=M) (@orderedRectBondSrc (2*R) (2*R))
  let d := graphFKDst (M:=M) (@orderedRectBondDst (2*R) (2*R))
  let J := graphFKCoupling (V:=Site (2*R+1)) M (fun _ : OrderedRectBond (2*R) (2*R)=>K) g
  let B := fun w=>fkPinnedBondWeight s d P ∅ J true w*F (w∘e∘Sum.inl)
  have hP : P.Nonempty := ⟨(Classical.choose (orderedCenteredHaloMeshPins_nonempty h M)),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Classical.choose_spec (orderedCenteredHaloMeshPins_nonempty h M)⟩⟩
  have hH (a : OrderedCenteredHaloMeshDropped r R M) :
      (s∘e) (.inr a)∈P ∧ (d∘e) (.inr a)∈P := by
    simp only [P,orderedCenteredHaloMeshPinList,Finset.mem_filter,Finset.mem_univ,true_and]
    exact orderedCenteredHaloMesh_dropped_pinned h M a
  have hAB (a : OrderedCenteredHaloMeshKept r M⊕OrderedCenteredHaloMeshDropped r R M→Bool) :
      B (fkReindexBits e a)=fkPinnedBondWeight (s∘e) (d∘e) P ∅ (J∘e) true a*F (a∘Sum.inl) := by
    unfold B
    rw [orderedFKPlusPinnedBondWeight_reindex e s d P J a]
    congr 1
    apply congrArg F
    funext x
    simp [fkReindexBits]
  change (∑ w,B w)=_
  rw [←Equiv.sum_comp (fkReindexBits e) B]
  simp_rw [hAB]
  have hDrop := orderedWireRetained_weighted_sum (s∘e) (d∘e) (J∘e) P hP hH F
  refine Eq.trans ?_ (hDrop.trans ?_)
  · exact Finset.sum_congr (by ext a; simp) (fun _ _=>rfl)
  · apply Finset.sum_congr (by ext a; simp)
    intro a _
    exact congrArg (· * F a) (orderedCenteredHaloMesh_retained_weight h M K g P
      (orderedCenteredHaloMeshPinList_coe r R M) a)

theorem orderedCenteredHaloMesh_retainedLaw {r R : ℕ} (h : r<R) (M : ℕ) (K g : ℝ)
    (F : (OrderedCenteredHaloMeshKept r M→Bool)→ℝ) :
    let e := orderedCenteredHaloMeshEdgeClass h M
    let P := orderedCenteredHaloMeshPinList r R M
    ((∑ w : GraphFKEdge (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) M→Bool,
      fkPinnedBondWeight (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        P ∅ (graphFKCoupling M (fun _=>K) g) true w*F (w∘e∘Sum.inl)) /
      (∑ w,fkPinnedBondWeight (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        P ∅ (graphFKCoupling M (fun _=>K) g) true w)) =
      (∑ a : OrderedCenteredHaloMeshKept r M→Bool,
        ghostPermanentPlusWeight M orderedRectBondSrc orderedRectBondDst (criticalExitInner r)
          (fun _=>K) (fun _=>K) g a*F a) /
       (∑ a,ghostPermanentPlusWeight M orderedRectBondSrc orderedRectBondDst (criticalExitInner r)
          (fun _=>K) (fun _=>K) g a) := by
  dsimp only
  have hN := orderedCenteredHaloMesh_raw_retainedSum h M K g F
  have hD := orderedCenteredHaloMesh_raw_retainedSum h M K g (fun _=>1)
  dsimp only at hN hD
  simp only [mul_one] at hD
  rw [hN,hD]

end TFIMCKG
