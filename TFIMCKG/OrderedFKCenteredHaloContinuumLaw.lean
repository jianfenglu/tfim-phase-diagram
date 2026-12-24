module
public import TFIMCKG.OrderedFKCenteredHaloMeshLaw
public import TFIMCKG.OrderedFKWiredDyadicPhysicalCylinderLimit
public import TFIMCKG.OrderedFKWiredDummyMarginal

/-! Actual normalized continuum halo calibration on arbitrary finite
dyadic physical-tag families. Dummy ghost/shell marks are integrated,
not compared to real crossing marks. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology BigOperators

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]

theorem orderedWiredMesh_countTilt_eq_pinnedTest
    (M : ℕ) (s d : E→V) (J : E→ℝ) (g : ℝ) (P : Set V)
    (F : (GraphFKEdge V E M→Bool)→ℝ) :
    let pins : Finset (GraphFKVertex V M) := Finset.univ.filter (fun z=>z.1∈P)
    meshCountTiltedMean M (graphMeshTrotterOpen M J g)
      (graphMeshUnpinnedClusters M s d P) F =
    ((∑ w,fkPinnedBondWeight (graphFKSrc s) (graphFKDst d) pins ∅
      (graphFKCoupling M J g) true w*F w) /
      ∑ w,fkPinnedBondWeight (graphFKSrc s) (graphFKDst d) pins ∅ (graphFKCoupling M J g) true w) := by
  dsimp only
  let Q : Finset (GraphFKVertex V M) := Finset.univ.filter (fun z=>z.1∈P)
  have hQ : (Q:Set (GraphFKVertex V M))=Prod.fst ⁻¹' P := by ext z; simp [Q]
  have hB (a : GraphFKEdge V E M→Bool) :
      fkBondWeight (graphFKCoupling M J g) a=bernoulliProductMass (graphMeshTrotterOpen M J g) a := by
    unfold fkBondWeight bernoulliProductMass
    apply Finset.prod_congr rfl
    intro e _
    cases a e <;> simp [graphMeshTrotterOpen,bernoulliBitMass]
  change _ = ((∑ w,fkPinnedBondWeight (graphFKSrc s) (graphFKDst d) Q ∅
      (graphFKCoupling M J g) true w*F w) /
    ∑ w,fkPinnedBondWeight (graphFKSrc s) (graphFKDst d) Q ∅ (graphFKCoupling M J g) true w)
  unfold meshCountTiltedMean graphMeshUnpinnedClusters
  simp_rw [fkPinnedBondWeight_plus_eq_unpinned_count,Finset.coe_empty,Set.union_empty,hQ,hB]
  apply congrArg₂ (·/·) <;> apply Finset.sum_congr (by ext; simp) <;> intro a _ <;> ring

section Dyadic
variable [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)] [Nonempty V]

theorem orderedFKWiredDyadicPhysical_indexed_tendsto (s d : E→V) (P : Set V)
    (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (q : I→OrderedFKDyadicIndex (E⊕V)) (F : (I→Bool)→ℝ) (hF : ∀ a,|F a|≤1) :
    Tendsto (fun M : ℕ=>meshCountTiltedMean M (graphMeshTrotterOpen M J g)
      (graphMeshUnpinnedClusters M s d P) (fun ω=>F (fun i=>orderedFKMeshDyadicCode M ω (q i)))) atTop
      (𝓝 (∫ w,F (fun i=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w (q i))
        ∂orderedPhysicalFKWiredMarkLaw s d P J hJ g hg)) := by
  let S : Finset (OrderedFKDyadicIndex (E⊕V)) := Finset.univ.image q
  let a (i : I) : S := ⟨q i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let G (b : S→Bool) := F (b∘a)
  exact orderedFKWiredDyadicPhysical_cylinder_tendsto s d P J hJ g hg S G (fun _=>hF _)

end Dyadic

abbrev OrderedHaloPhysicalRetainedTag (r : ℕ) :=
  OrderedCenteredHaloRetention r ⊕ Site (2*r+1)

def orderedHaloAugmentedRetainedTag (r : ℕ) (z : OrderedHaloPhysicalRetainedTag r) :
    OrderedCenteredHaloRetention r ⊕ (Site (2*r+1)⊕Unit) :=
  z.map id Sum.inl

def orderedCenteredHaloShellRetainedTag {r R : ℕ} (h : r<R) (z : OrderedHaloPhysicalRetainedTag r) :
    OrderedRectBond (2*R) (2*R) ⊕ Site (2*R+1) :=
  z.map (fun e=>orderedCenteredHaloEdgeClass h (.inl e))
    (fun x=>orderedCenteredDLRVertexEquiv h (.inl x))

def orderedCenteredHaloPhysicalMeshEdge (r M : ℕ)
    (z : OrderedHaloPhysicalRetainedTag r) (j : Fin (M+1)) : OrderedCenteredHaloMeshKept r M :=
  match z with
  | .inl (.inl e)=>.inl (.inl (e,j))
  | .inl (.inr e)=>.inr (e,j)
  | .inr x=>.inl (.inr (x,j))

def orderedCenteredHaloKeptMeshDyadicCode (r M : ℕ)
    (a : OrderedCenteredHaloMeshKept r M→Bool)
    (z : OrderedFKDyadicIndex (OrderedHaloPhysicalRetainedTag r)) : Bool :=
  if z.1.isRight then !(decide (∃ j : Fin (M+1),
    fkTimeBin (M+1) ((z.2.2:ℝ)/(2:ℝ)^z.2.1)≤(j.val:ℤ) ∧
    (j.val:ℤ)<fkTimeBin (M+1) (((z.2.2:ℝ)+1)/(2:ℝ)^z.2.1) ∧
    a (orderedCenteredHaloPhysicalMeshEdge r M z.1 j)=false))
  else decide (∃ j : Fin (M+1),
    fkTimeBin (M+1) ((z.2.2:ℝ)/(2:ℝ)^z.2.1)≤(j.val:ℤ) ∧
    (j.val:ℤ)<fkTimeBin (M+1) (((z.2.2:ℝ)+1)/(2:ℝ)^z.2.1) ∧
    a (orderedCenteredHaloPhysicalMeshEdge r M z.1 j)=true)

/-- Literally the same finite dyadic time bins and physical labels
on the two meshes. -/
theorem orderedCenteredHaloMeshDyadic_retained_match {r R : ℕ} (h : r<R) (M : ℕ)
    (w : GraphFKEdge (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) M→Bool)
    (z : OrderedFKDyadicIndex (OrderedHaloPhysicalRetainedTag r)) :
    orderedFKMeshDyadicCode M w (orderedCenteredHaloShellRetainedTag h z.1,z.2) =
      orderedCenteredHaloKeptMeshDyadicCode r M (w∘orderedCenteredHaloMeshEdgeClass h M∘Sum.inl) z := by
  rcases z with ⟨(e|e)|x,n,k⟩ <;>
    simp [orderedFKMeshDyadicCode,orderedFKMeshDyadicOccupies,orderedFKMeshHasMark,
      orderedFKTagIsDeath,orderedCenteredHaloKeptMeshDyadicCode,orderedCenteredHaloPhysicalMeshEdge,
      Function.comp_def,orderedCenteredHaloShellRetainedTag,orderedCenteredHaloMeshEdgeClass] <;>
    exact decide_eq_decide.mpr Iff.rfl

theorem orderedCenteredHaloAugmentedMeshDyadic_retained_match (r M : ℕ)
    (w : GhostExtraMeshEdge (Site (2*r+1)) (OrderedCenteredHaloInterior r) (OrderedCenteredHaloCrossing r) M→Bool)
    (z : OrderedFKDyadicIndex (OrderedHaloPhysicalRetainedTag r)) :
    orderedFKMeshDyadicCode M w (orderedHaloAugmentedRetainedTag r z.1,z.2) =
      orderedCenteredHaloKeptMeshDyadicCode r M ((ghostExtraMeshBitsEquiv M).symm w).1 z := by
  rcases z with ⟨(e|e)|x,n,k⟩ <;>
    simp [orderedFKMeshDyadicCode,orderedFKMeshDyadicOccupies,orderedFKMeshHasMark,
      orderedFKTagIsDeath,orderedCenteredHaloKeptMeshDyadicCode,orderedCenteredHaloPhysicalMeshEdge,
      Function.comp_def,orderedHaloAugmentedRetainedTag,ghostExtraMeshBitsEquiv,ghostExtraMeshEdgeEquiv] <;>
    exact decide_eq_decide.mpr Iff.rfl

theorem orderedHaloAugmentedMeshPins_filter_eq (r M : ℕ) :
    (Finset.univ.filter (fun z : GraphFKVertex (Site (2*r+1)⊕Unit) M=>z.1∈({Sum.inr ()}:Set _)))=
      graphPinColumns M (extraGraphGhostSet (Site (2*r+1))) := by
  ext z
  rcases z with ⟨z,t⟩
  simp [graphPinColumns,extraGraphGhostSet,eq_comm]

set_option maxHeartbeats 400000 in
/-- Exact R→R+1 halo registration of the normalized finite continuum
laws on *all* retained finite dyadic mark observations. An inner
death label and each crossing bridge retain spatial identity. -/
theorem orderedCenteredHaloContinuum_retainedDyadic {r R : ℕ} (h : r<R)
    [MeasurableSpace (OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))]
    [MeasurableSingletonClass (OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))]
    [MeasurableSpace (OrderedCenteredHaloRetention r⊕(Site (2*r+1)⊕Unit))]
    [MeasurableSingletonClass (OrderedCenteredHaloRetention r⊕(Site (2*r+1)⊕Unit))]
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (q : I→OrderedFKDyadicIndex (OrderedHaloPhysicalRetainedTag r))
    (F : (I→Bool)→ℝ) (hF : ∀ a,|F a|≤1) :
    (∫ w,F (fun i=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w
      (orderedCenteredHaloShellRetainedTag h (q i).1,(q i).2))
      ∂orderedPhysicalFKWiredMarkLaw orderedRectBondSrc orderedRectBondDst
        (orderedCenteredHaloPinned r R) (fun _=>K) (fun _=>hK) g hg) =
    ∫ w,F (fun i=>orderedFKDyadicOpenCode id orderedFKTagIsDeath w
      (orderedHaloAugmentedRetainedTag r (q i).1,(q i).2))
      ∂orderedPhysicalFKWiredMarkLaw (ghostFieldGraphSrc orderedRectBondSrc (criticalExitInner r))
        (ghostFieldGraphDst orderedRectBondDst) ({Sum.inr ()}:Set (Site (2*r+1)⊕Unit))
        (fun _=>K) (fun _=>hK) g hg := by
  let N := fun _ : OrderedRectBond (2*R) (2*R)=>K
  let J := fun _ : OrderedCenteredHaloRetention r=>K
  let X := orderedCenteredHaloPinned r R
  let Y : Set (Site (2*r+1)⊕Unit) := {Sum.inr ()}
  let s := @orderedRectBondSrc (2*R) (2*R)
  let d := @orderedRectBondDst (2*R) (2*R)
  let S := ghostFieldGraphSrc orderedRectBondSrc (criticalExitInner r)
  let D := ghostFieldGraphDst (H:=CriticalSquareExit r) (V:=Site (2*r+1)) orderedRectBondDst
  let x (i : I) := (orderedCenteredHaloShellRetainedTag h (q i).1,(q i).2)
  let y (i : I) := (orderedHaloAugmentedRetainedTag r (q i).1,(q i).2)
  have hX := orderedFKWiredDyadicPhysical_indexed_tendsto s d X N (fun _=>hK) g hg x F hF
  have hY := orderedFKWiredDyadicPhysical_indexed_tendsto S D Y J (fun _=>hK) g hg y F hF
  apply tendsto_nhds_unique hX
  apply hY.congr
  intro M
  rw [orderedWiredMesh_countTilt_eq_pinnedTest,orderedWiredMesh_countTilt_eq_pinnedTest]
  let G (a : OrderedCenteredHaloMeshKept r M→Bool) :=
    F (fun i=>orderedCenteredHaloKeptMeshDyadicCode r M a (q i))
  have hJ : Sum.elim (fun _ : OrderedCenteredHaloInterior r=>K) (fun _ : CriticalSquareExit r=>K)=J := by
    funext z
    cases z <;> rfl
  have hA := orderedWiredGhostMesh_retained_normalized M orderedRectBondSrc orderedRectBondDst
    (criticalExitInner r) (fun _=>K) (fun _=>K) g G
  have hB := orderedCenteredHaloMesh_retainedLaw h M K g G
  rw [hJ] at hA
  simp only at hB
  simp only [x,y,orderedCenteredHaloMeshDyadic_retained_match,
    orderedCenteredHaloAugmentedMeshDyadic_retained_match]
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
