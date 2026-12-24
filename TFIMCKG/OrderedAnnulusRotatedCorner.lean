module
public import TFIMCKG.OrderedAnnulusRotatedSupport
public import TFIMCKG.OrderedAnnulusCornerConnector

/-! Exact normalized free rate and literal corner connector in the
physical inset annulus. Uses the original circle and normalizer. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

local instance (priority := high) orderedAnnulusCornerDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

theorem orderedSquareQuarterMesh_connection (n M : ℕ)
    (w : GraphFKEdge (OrderedRectSite n n) (OrderedRectBond n n) M → Bool)
    (x y : GraphFKVertex (OrderedRectSite n n) M) :
    let e := orderedSquareQuarterMeshBonds n M
    let v := orderedSquareQuarterMeshSites n M
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) (w ∘ e) x y ↔
      fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w (v x) (v y) := by
  dsimp only
  let e := orderedSquareQuarterMeshBonds n M
  let v := orderedSquareQuarterMeshSites n M
  constructor
  · exact orderedIntrinsicConnected_map_forward_unordered v e _ _ _ _ _ _
      (orderedSquareQuarterMesh_incidence n M) (fun _ hx => hx)
  · intro hw
    have hi (j) :
        (v.symm (graphFKSrc orderedRectBondSrc j) = graphFKSrc orderedRectBondSrc (e.symm j) ∧
        v.symm (graphFKDst orderedRectBondDst j) = graphFKDst orderedRectBondDst (e.symm j)) ∨
        (v.symm (graphFKSrc orderedRectBondSrc j) = graphFKDst orderedRectBondDst (e.symm j) ∧
        v.symm (graphFKDst orderedRectBondDst j) = graphFKSrc orderedRectBondSrc (e.symm j)) := by
      have hs := orderedSquareQuarterMesh_incidence n M (e.symm j)
      change (v (graphFKSrc orderedRectBondSrc (e.symm j)) = graphFKSrc orderedRectBondSrc (e (e.symm j)) ∧
        v (graphFKDst orderedRectBondDst (e.symm j)) = graphFKDst orderedRectBondDst (e (e.symm j))) ∨
        (v (graphFKSrc orderedRectBondSrc (e.symm j)) = graphFKDst orderedRectBondDst (e (e.symm j)) ∧
        v (graphFKDst orderedRectBondDst (e.symm j)) = graphFKSrc orderedRectBondSrc (e (e.symm j))) at hs
      rw [e.apply_symm_apply] at hs
      rcases hs with ⟨hs,hd⟩|⟨hs,hd⟩
      · exact Or.inl ⟨by rw [← hs,v.symm_apply_apply],by rw [← hd,v.symm_apply_apply]⟩
      · exact Or.inr ⟨by rw [← hd,v.symm_apply_apply],by rw [← hs,v.symm_apply_apply]⟩
    have h1 := orderedIntrinsicConnected_map_forward_unordered v.symm e.symm _ _ _ _ w (w ∘ e)
      hi (fun j hj => by simpa only [Function.comp_apply,e.apply_symm_apply] using hj) hw
    change fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (w ∘ e) (v.symm (v x)) (v.symm (v y)) at h1
    rw [v.symm_apply_apply,v.symm_apply_apply] at h1
    exact h1

/-- Exact equality of the free reference rates before any graph
embedding, including all time-zero queries and all FK normalizers. -/
theorem orderedFKSquareQuarter_reference_rate (n M : ℕ) (K g : ℝ)
    (x y : GraphFKVertex (OrderedRectSite n n) M) :
    let src := graphFKSrc (M:=M) (@orderedRectBondSrc n n)
    let dst := graphFKDst (M:=M) (@orderedRectBondDst n n)
    let S := graphFKSrc (M:=M) (@orderedRectBondSrc n n)
    let D := graphFKDst (M:=M) (@orderedRectBondDst n n)
    let Q := graphFKCoupling (V:=OrderedRectSite n n) M (fun _ : OrderedRectBond n n => K) g
    let J := graphFKCoupling (V:=OrderedRectSite n n) M (fun _ : OrderedRectBond n n => K) g
    let v := orderedSquareQuarterMeshSites n M
    orderedFKWeightedEvent (fkFreeBondMarginal src dst Q) (fun w => fkIntrinsicConnected src dst w x y) =
      orderedFKWeightedEvent (fkFreeBondMarginal S D J)
        (fun w => fkIntrinsicConnected S D w (v x) (v y)) := by
  dsimp only
  rw [orderedFKWeightedEvent_eq_average,orderedFKWeightedEvent_eq_average]
  apply orderedFKAverage_iso (orderedSquareQuarterMeshSites n M) (orderedSquareQuarterMeshBonds n M)
  · intro i
    exact orderedSquareQuarterMesh_incidence n M i
  · intro i
    rcases i with i|i <;> rfl
  · intro w
    have hConn := orderedSquareQuarterMesh_connection n M w x y
    by_cases hx : fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (w ∘ orderedSquareQuarterMeshBonds n M) x y
    · simpa only [hx,ite_true] using (show (1:ℝ) = if fkIntrinsicConnected
          (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w
          (orderedSquareQuarterMeshSites n M x) (orderedSquareQuarterMeshSites n M y) then 1 else 0 by
        simp [hConn.mp hx])
    · have hy : ¬fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w
          (orderedSquareQuarterMeshSites n M x) (orderedSquareQuarterMeshSites n M y) := fun H => hx (hConn.mpr H)
      simp [hx,hy]

/-- Turn through a fixed corner square from one inset side
to the next. Both endpoints are on their actual respective
inset lines; the rotation never changes their clock coordinate. -/
theorem orderedAnnulusRotatedCorner_supported {j w n M o : ℕ}
    {G : Type*} [Fintype G] (ho : 0 < o) (hn : o+n < w) (hw : w ≤ j) (hfit : o+n ≤ 2*j)
    (q : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (s d : G → OrderedSquareMeshVertex j M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d) (orderedAnnulusRectStrength (2*j) (2*j) M K g J)) b) :
    let R := orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q
    let t := orderedRectTranslateMeshSites M hfit hfit
    Real.exp (-2*g*(Fintype.card (OrderedRectSite n n):ℝ)) *
      (1-Real.exp (-K))^Fintype.card (OrderedRectBond n n) ≤
    orderedFKWeightedEvent
      (fun a => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusRectStrength (2*j) (2*j) M K g J) (a,b))
      (fun a => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusMeshMask w a) (R (t ((Fin.last n,0),0))) (R (t ((0,Fin.last n),0)))) := by
  dsimp only
  let u : OrderedAnnulusRectVertex n n M := ((0,0),0)
  let v : OrderedAnnulusRectVertex n n M := ((Fin.last n,Fin.last n),0)
  have hu : orderedSquareQuarterMeshSites n M u = ((Fin.last n,0),0) := by
    change ((Fin.rev (0:Fin (n+1)),0),0) = _
    simp
  have hv : orderedSquareQuarterMeshSites n M v = ((0,Fin.last n),0) := by
    change (((Fin.last n).rev,Fin.last n),0) = _
    simp
  have h0 := orderedRectCorner_free_rate (n:=n) (h:=n) (M:=M) K g hK hg
  have hRot := orderedFKSquareQuarter_reference_rate n M K g u v
  dsimp only at hRot
  rw [hu,hv] at hRot
  have h := orderedAnnulusRotatedPatch_embedded_rate (x:=o) (y:=o)
    ho ho (by omega) hn hw hfit hfit q K g hK hg s d J hJ b hb
    ((Fin.last n,0),0) ((0,Fin.last n),0)
  exact (h0.trans_eq hRot).trans h

end TFIMCKG
