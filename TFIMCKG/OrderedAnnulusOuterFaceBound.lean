module
public import TFIMCKG.OrderedAnnulusOuterFaceChart
public import TFIMCKG.OrderedAnnulusNormalizeStopping

/-! Eventual comparison in the single normalized ambient box,
for the actual top-face window, with fixed C* independent of D.
There is no circular ambient uniqueness assumption. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology

theorem orderedAnnulusOuterFace_eventually
    (B n j left a : ℕ) (hj : j<n) (hBn : n≤B)
    (K g u : ℝ) (hK : 0≤K) (hg : 0<g)
    [MeasurableSpace (OrderedRectBond (2*B) (B-j) ⊕ OrderedRectSite (2*B) (B-j))]
    [MeasurableSingletonClass (OrderedRectBond (2*B) (B-j) ⊕ OrderedRectSite (2*B) (B-j))] :
    let hx : 0+2*B≤2*B := by omega
    let hy : B+j+(B-j)≤2*B := by omega
    let A := fun x : OrderedRectSite (2*B) (B-j) =>
      x ∈ orderedRectBottomSources (orderedRectFaceInterval left a)
    let T := fun y : OrderedRectSite (2*B) (B-j) =>
      y ∈ orderedRectRowBand (n-j) 0 (2*B+1)
    orderedCircleFaceArmFailure orderedRectBondSrc orderedRectBondDst (fun _ => K) (fun _ => hK)
      g hg.le A T < u →
    ∀ᶠ M : ℕ in atTop,
      let e := orderedRectTranslateMeshBonds M hx hy
      let S := graphFKSrc (M:=M) (@orderedRectBondSrc (2*B) (2*B))
      let D := graphFKDst (M:=M) (@orderedRectBondDst (2*B) (2*B))
      let Q := graphFKCoupling (V:=OrderedRectSite (2*B) (2*B)) (E:=OrderedRectBond (2*B) (2*B)) M (fun _ => K) g
      fkFreeAverage S D Q
        (fun w => if ¬orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst A T (w ∘ e)
          then 1 else 0) ≤ u := by
  dsimp only
  intro hu
  let hx : 0+2*B≤2*B := by omega
  let hy : B+j+(B-j)≤2*B := by omega
  let A := fun x : OrderedRectSite (2*B) (B-j) =>
      x ∈ orderedRectBottomSources (orderedRectFaceInterval left a)
  let T := fun y : OrderedRectSite (2*B) (B-j) =>
      y ∈ orderedRectRowBand (n-j) 0 (2*B+1)
  have h := (tendsto_order.mp
    (orderedMeshFaceArmFailure_tendsto orderedRectBondSrc orderedRectBondDst
      (fun _ => K) (fun _ => hK) g hg A T)).2 u hu
  filter_upwards [h] with M hM
  let e := orderedRectTranslateMeshBonds M hx hy
  let v := orderedRectTranslateMeshSites M hx hy
  let S := graphFKSrc (M:=M) (@orderedRectBondSrc (2*B) (2*B))
  let D := graphFKDst (M:=M) (@orderedRectBondDst (2*B) (2*B))
  let Q := graphFKCoupling (V:=OrderedRectSite (2*B) (2*B)) (E:=OrderedRectBond (2*B) (2*B)) M (fun _ => K) g
  have H := orderedAnnulusFace_bad_embed v e orderedRectBondSrc orderedRectBondDst S D
    (fun _ => K) g Q (graphFKCoupling_nonneg M _ g hg (fun _ => hK))
    (by intro b; rcases b with b|b <;> rfl) (orderedRectTranslateMesh_incidence M hx hy) A T
  rw [orderedFKWeightedEvent_eq_average,orderedFKWeightedEvent_eq_average] at H
  calc
    _ = fkFreeAverage S D Q (fun w =>
        @ite ℝ (¬orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst A T (w ∘ e))
          (Classical.propDecidable _) 1 0) := by
      apply congrArg (fkFreeAverage S D Q)
      funext w
      by_cases hW : orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst A T (w ∘ e)
      · simp only [show orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst
            (fun x => x ∈ orderedRectBottomSources (orderedRectFaceInterval left a))
            (fun y => y ∈ orderedRectRowBand (n-j) 0 (2*B+1))
            (w ∘ orderedRectTranslateMeshBonds M hx hy) from hW,
          hW,not_true_eq_false,ite_false]
      · simp only [show ¬orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst
            (fun x => x ∈ orderedRectBottomSources (orderedRectFaceInterval left a))
            (fun y => y ∈ orderedRectRowBand (n-j) 0 (2*B+1))
            (w ∘ orderedRectTranslateMeshBonds M hx hy) from hW,
          hW,not_false_eq_true,ite_true]
    _ ≤ _ := H
    _ = orderedMeshFaceArmFailure orderedRectBondSrc orderedRectBondDst (fun _ => K) g A T M := by
      unfold orderedMeshFaceArmFailure
      apply congrArg (fkFreeAverage (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (graphFKCoupling M (fun _ => K) g))
      funext a
      by_cases hA : orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst A T a <;> simp [hA]
    _ ≤ _ := hM.le

end TFIMCKG
