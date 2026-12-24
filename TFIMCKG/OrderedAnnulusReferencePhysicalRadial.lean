module
public import TFIMCKG.OrderedDyadicMarkedChart
public import TFIMCKG.OrderedRectSquarePhysicalBonds
public import TFIMCKG.OrderedFKChartRadialTests
public import TFIMCKG.OrderedTrotterSupMetric

/-! The physical radial two-arm test is literally the same event
as the annulus square failure used in the equilibrium estimates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedAnnulusRadius_eq_free_sup (B M : ℕ) (u : FKTrotterVertex (2*B+1) M) (t : Fin (M+1)) :
    orderedAnnulusSiteRadius (B,B) u.1=
      orderedTrotterSupMetric .free (criticalBoxCenter B,t) u := by
  unfold orderedAnnulusSiteRadius orderedTrotterSupMetric disorderedCoordinateDistance Nat.dist
  change max (max (u.1.1.val-B) (B-u.1.1.val)) (max (u.1.2.val-B) (B-u.1.2.val))=
      max (B-u.1.1.val+(u.1.1.val-B)) (B-u.1.2.val+(u.1.2.val-B))
  simp only [max_def]
  split_ifs <;> omega

theorem orderedAnnulusSquareFail_iff_radial (B M n : ℕ) (w : OES B M→Bool) :
    orderedAnnulusSquareFail B M n w ↔
      orderedFKRadialTwoArmFailure (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
        (fun u=>orderedAnnulusSiteRadius (B,B) u.1) w n := by
  let a (e : OrderedRectBond (2*B) (2*B)×Fin (M+1)) := w (.inl e)
  let δ (x : OrderedRectSite (2*B) (2*B)×Fin (M+1)) := !(w (.inr x))
  have hw : markedOpen a δ=w := by
    funext e
    rcases e with e|e <;> simp [markedOpen,a,δ]
  have hMask :
      maskedGraphMesh (orderedAnnulusSquareMask B n) w =
        markedOpen (maskedMarkedBridge (orderedAnnulusSquareMask B n) a) δ := by
    funext e
    rcases e with e|e <;> simp [maskedGraphMesh,markedOpen,maskedMarkedBridge,a,δ]
  have h := orderedRectPhaseTwoArm_iff_radial (B:=B) n a δ
  dsimp only at h
  rw [hw] at h
  unfold orderedAnnulusSquareFail orderedMeshTwoArmFailure
  unfold orderedPhaseTwoArmFailure at h
  rw [hMask]
  -- The marked and Trotter source/destination interpretations agree by inspection.
  have hs : markedSrc (P:=Fin (M+1)) (@orderedRectBondSrc (2*B) (2*B)) =
      graphFKSrc (M:=M) orderedRectBondSrc := by
    funext e
    rcases e with ⟨a,t⟩|⟨x,t⟩ <;> rfl
  have hd : markedDst (@orderedRectBondDst (2*B) (2*B)) (fun t : Fin (M+1)=>t+1) =
      graphFKDst (M:=M) orderedRectBondDst := by
    funext e
    rcases e with ⟨a,t⟩|⟨x,t⟩ <;> rfl
  simpa only [hw,hs,hd,orderedAnnulusSquareS,orderedAnnulusSquareD] using h

theorem orderedAnnulusSquareFail_iff_physical_radial (B M n : ℕ)
    (a : FKTrotterEdge (2*B+1) M .free→Bool) :
    orderedAnnulusSquareFail B M n (a ∘ orderedRectSquareMeshEquiv (2*B) M) ↔
      orderedFKRadialTwoArmFailure fkTrotterSrc fkTrotterDst
        (orderedTrotterSupMetric .free (criticalBoxCenter B,0)) a n := by
  let s := orderedAnnulusSquareS B M
  let d := orderedAnnulusSquareD B M
  let f := orderedRectSquareMeshEquiv (2*B) M
  let C : OrderedFKRadialChart (OVS B M) (FKTrotterVertex (2*B+1) M) (OES B M)
      (FKTrotterEdge (2*B+1) M .free) s d fkTrotterSrc fkTrotterDst :=
    { vertex := Function.Embedding.refl _
      edge := f.toEmbedding
      localRadius := fun u=>orderedAnnulusSiteRadius (B,B) u.1
      globalRadius := orderedTrotterSupMetric .free (criticalBoxCenter B,0)
      radius_eq := fun u=>(orderedAnnulusRadius_eq_free_sup B M u 0).symm
      incidence := orderedRectSquareMesh_incidence (2*B) M
      induced := fun e _ _=>f.surjective e }
  rw [orderedAnnulusSquareFail_iff_radial]
  have hAll (x : FKTrotterVertex (2*B+1) M) : x∈Set.range C.vertex := ⟨x,rfl⟩
  have hMask : orderedAnnulusRegionMask fkTrotterSrc fkTrotterDst (·∈Set.range C.vertex) a=a := by
    funext e
    simp [orderedAnnulusRegionMask,hAll (fkTrotterSrc e),hAll (fkTrotterDst e)]
  have h := orderedFKChart_radialTwoArmFailure_iff s d fkTrotterSrc fkTrotterDst C a n
    (fun x _=>hAll x) (by
      intro x y
      rw [hMask]
      apply orderedIntrinsicConnected_embedding_unordered C.vertex C.edge s d fkTrotterSrc fkTrotterDst
        _ _ C.incidence (fun _=>rfl) _ x y
      intro e _ _
      exact f.surjective e)
  rw [hMask] at h
  exact h

end TFIMCKG
