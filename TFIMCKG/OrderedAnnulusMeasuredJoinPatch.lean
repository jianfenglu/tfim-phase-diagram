module
public import TFIMCKG.OrderedAnnulusClockPeriod
public import TFIMCKG.OrderedAnnulusMeasuredDeath

/-! A contact pair is an actual supported event on the common
ambient mesh. Its end conditions use named old quotient labels. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

private theorem orderedAnnulusLocal_inward_origin {j p w : ℕ} (hj : 0<j)
    (hw₀ : 1<w) (hw : w≤j) (hp : 0<orderedAnnulusFaceOffset j p) :
    let x := orderedAnnulusFaceOffset j p
    let q := orderedAnnulusFaceIndex j p
    let e := orderedAnnulusInwardBond j q x (Nat.mod_lt _ (by omega))
    orderedAnnulusCrossOrigin orderedRectBondSrc orderedRectBondDst
      (fun z => j≤orderedAnnulusSiteRadius (j,j) z) e=orderedAnnulusFaceSite j q x 0 := by
  dsimp only
  let x := orderedAnnulusFaceOffset j p
  let q := orderedAnnulusFaceIndex j p
  have hx : x<2*j := Nat.mod_lt _ (by omega)
  let e := orderedAnnulusInwardBond j q x hx
  have he := orderedAnnulusInwardBond_incidence j q x hx
  have h₀ : j≤orderedAnnulusSiteRadius (j,j) (orderedAnnulusFaceSite j q x 0) := by
    simpa using (orderedAnnulusFaceSite_radius_ge (j:=j) (q:=q) (x:=x) (y:=0) (by omega))
  have hF := orderedAnnulusFreshColumn_fit (j:=j) (M:=0) (w:=w) (q:=q) hp hx hw₀ hw
  have h₁ : orderedAnnulusSiteRadius (j,j) (orderedAnnulusFaceSite j q x 1)<j :=
    (orderedAnnulusLocalInterior_radius_lt _).mp ⟨hF.1,hF.2.1,hF.2.2.1,hF.2.2.2.1⟩
  change orderedAnnulusCrossOrigin _ _ (fun z => j≤orderedAnnulusSiteRadius (j,j) z) e=_
  unfold orderedAnnulusCrossOrigin
  rcases he with ⟨hs,hd⟩|⟨hd,hs⟩
  · rw [hs,ite_eq_left h₀]
  · rw [hs,hd,ite_eq_right (Nat.not_le_of_lt h₁)]

def orderedAnnulusMeasuredEntry {N H cx cy j M : ℕ}
    (fit : OrderedAnnulusFit N H cx cy j) (w : OrderedAnnulusRectEdge N H M → Bool) (p : ℕ)
    (k : Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w)) :
    Finset (Fin (M+1)) :=
  orderedAnnulusClockWindow M (orderedAnnulusAmbientClockLabels fit w) p k

theorem orderedAnnulusMeasuredEntry_disjoint {N H cx cy j M width p p' : ℕ}
    (fit : OrderedAnnulusFit N H cx cy j) (hj : 0<j) (hw₀ : 1<width) (hw : width≤j)
    (hp : 0<orderedAnnulusFaceOffset j p) (hp' : 0<orderedAnnulusFaceOffset j p')
    (w : OrderedAnnulusRectEdge N H M → Bool)
    (k k' : Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w))
    (hk : k≠k') :
    let e := orderedAnnulusInwardBond j (orderedAnnulusFaceIndex j p) (orderedAnnulusFaceOffset j p) (Nat.mod_lt _ (by omega))
    let e' := orderedAnnulusInwardBond j (orderedAnnulusFaceIndex j p') (orderedAnnulusFaceOffset j p') (Nat.mod_lt _ (by omega))
    Disjoint (orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e (orderedAnnulusMeasuredEntry fit w p k))
      (orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e' (orderedAnnulusMeasuredEntry fit w p' k')) := by
  let s := @orderedRectBondSrc (2*j) (2*j)
  let d := @orderedRectBondDst (2*j) (2*j)
  let R := fun z : OrderedRectSite (2*j) (2*j) => j≤orderedAnnulusSiteRadius (j,j) z
  let L (u : OrderedRectSite (2*j) (2*j) × Fin (M+1)) :=
    Quotient.mk (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w)
      (orderedAnnulusAmbientSites M fit u)
  intro e e'
  have he : orderedAnnulusMeasuredDeathWindow M s d R L k e = orderedAnnulusMeasuredEntry fit w p k := by
    unfold orderedAnnulusMeasuredDeathWindow
    rw [orderedAnnulusLocal_inward_origin (p:=p) hj hw₀ hw hp]
    rfl
  have he' : orderedAnnulusMeasuredDeathWindow M s d R L k' e' = orderedAnnulusMeasuredEntry fit w p' k' := by
    unfold orderedAnnulusMeasuredDeathWindow
    rw [orderedAnnulusLocal_inward_origin (p:=p') hj hw₀ hw hp']
    rfl
  rw [← he,← he']
  exact orderedAnnulusMeasuredPairEntry_disjoint M s d R L k k' hk e e'

theorem orderedAnnulusMeasuredEntry_mem {N H cx cy j M : ℕ}
    (fit : OrderedAnnulusFit N H cx cy j) (w : OrderedAnnulusRectEdge N H M → Bool)
    (p : ℕ) (k : Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w))
    (t : Fin (M+1)) :
    t∈orderedAnnulusMeasuredEntry fit w p k ↔
      Quotient.mk (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w)
        (orderedAnnulusAmbientClockVertex M fit p t)=k :=
  orderedAnnulusClockWindow_mem M _ p k t

def orderedAnnulusContactLabelPred {N H cx cy j M : ℕ} (fit : OrderedAnnulusFit N H cx cy j)
    (w : OrderedAnnulusRectEdge N H M → Bool)
    (k : Quotient (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w)) :
    OrderedSquareMeshVertex j M → Prop :=
  fun u => Quotient.mk (fkClusterSetoid (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w)
    (orderedAnnulusAmbientSites M fit u)=k

end TFIMCKG
