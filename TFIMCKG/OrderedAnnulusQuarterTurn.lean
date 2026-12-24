module
public import TFIMCKG.OrderedAnnulusEmbeddedRate

/-! Exchange the physical spatial axes of a Trotter patch,
preserving its full periodic clock, edge strengths, and exact
normalized seam-connection event. Vertical and horizontal joining
certificates use the same reference probability. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedRectSwapSites (n h : ℕ) : OrderedRectSite n h ≃ OrderedRectSite h n :=
  Equiv.prodComm _ _

def orderedRectSwapBonds (n h : ℕ) : OrderedRectBond n h ≃ OrderedRectBond h n where
  toFun
    | .inl (x,y) => .inr (y,x)
    | .inr (x,y) => .inl (y,x)
  invFun
    | .inl (x,y) => .inr (y,x)
    | .inr (x,y) => .inl (y,x)
  left_inv := by rintro (⟨x,y⟩|⟨x,y⟩) <;> rfl
  right_inv := by rintro (⟨x,y⟩|⟨x,y⟩) <;> rfl

def orderedRectSwapMeshSites (n h M : ℕ) :
    GraphFKVertex (OrderedRectSite n h) M ≃ GraphFKVertex (OrderedRectSite h n) M :=
  Equiv.prodCongr (orderedRectSwapSites n h) (Equiv.refl _)

def orderedRectSwapMeshBonds (n h M : ℕ) :
    GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M ≃
      GraphFKEdge (OrderedRectSite h n) (OrderedRectBond h n) M :=
  Equiv.sumCongr (Equiv.prodCongr (orderedRectSwapBonds n h) (Equiv.refl _))
    (orderedRectSwapMeshSites n h M)

theorem orderedRectSwapMesh_incidence (n h M : ℕ)
    (i : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M) :
    let e := orderedRectSwapMeshBonds n h M
    let v := orderedRectSwapMeshSites n h M
    v (graphFKSrc orderedRectBondSrc i) = graphFKSrc orderedRectBondSrc (e i) ∧
      v (graphFKDst orderedRectBondDst i) = graphFKDst orderedRectBondDst (e i) := by
  rcases i with ⟨(⟨x,y⟩|⟨x,y⟩),t⟩|⟨⟨x,y⟩,t⟩ <;> exact ⟨rfl,rfl⟩

theorem orderedRectSwapMesh_connection (n h M : ℕ)
    (w : GraphFKEdge (OrderedRectSite h n) (OrderedRectBond h n) M → Bool)
    (x y : GraphFKVertex (OrderedRectSite n h) M) :
    let e := orderedRectSwapMeshBonds n h M
    let v := orderedRectSwapMeshSites n h M
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) (w ∘ e) x y ↔
      fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w (v x) (v y) := by
  dsimp only
  let e := orderedRectSwapMeshBonds n h M
  let v := orderedRectSwapMeshSites n h M
  constructor
  · exact orderedIntrinsicConnected_map_forward v e _ _ _ _ _ _
      (orderedRectSwapMesh_incidence n h M) (fun _ hx => hx)
  · intro hw
    have hi (j) : v.symm (graphFKSrc orderedRectBondSrc j) = graphFKSrc orderedRectBondSrc (e.symm j) ∧
        v.symm (graphFKDst orderedRectBondDst j) = graphFKDst orderedRectBondDst (e.symm j) := by
      have hs := orderedRectSwapMesh_incidence n h M (e.symm j)
      change v (graphFKSrc orderedRectBondSrc (e.symm j)) = graphFKSrc orderedRectBondSrc (e (e.symm j)) ∧
        v (graphFKDst orderedRectBondDst (e.symm j)) = graphFKDst orderedRectBondDst (e (e.symm j)) at hs
      rw [e.apply_symm_apply] at hs
      obtain ⟨hs,hd⟩ := hs
      exact ⟨by rw [← hs,v.symm_apply_apply],by rw [← hd,v.symm_apply_apply]⟩
    have h1 := orderedIntrinsicConnected_map_forward v.symm e.symm _ _ _ _ w (w ∘ e)
      hi (fun j hj => by simpa only [Function.comp_apply,e.apply_symm_apply] using hj) hw
    change fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (w ∘ e) (v.symm (v x)) (v.symm (v y)) at h1
    rw [v.symm_apply_apply,v.symm_apply_apply] at h1
    exact h1

/-- Exact equality of the free reference rates before any graph
embedding, including all time-zero queries and all FK normalizers. -/
theorem orderedFKRectSwap_reference_rate (n h M : ℕ) (K g : ℝ)
    (x y : GraphFKVertex (OrderedRectSite n h) M) :
    let src := graphFKSrc (M:=M) (@orderedRectBondSrc n h)
    let dst := graphFKDst (M:=M) (@orderedRectBondDst n h)
    let S := graphFKSrc (M:=M) (@orderedRectBondSrc h n)
    let D := graphFKDst (M:=M) (@orderedRectBondDst h n)
    let Q := graphFKCoupling (V:=OrderedRectSite n h) M (fun _ : OrderedRectBond n h => K) g
    let J := graphFKCoupling (V:=OrderedRectSite h n) M (fun _ : OrderedRectBond h n => K) g
    let v := orderedRectSwapMeshSites n h M
    orderedFKWeightedEvent (fkFreeBondMarginal src dst Q) (fun w => fkIntrinsicConnected src dst w x y) =
      orderedFKWeightedEvent (fkFreeBondMarginal S D J)
        (fun w => fkIntrinsicConnected S D w (v x) (v y)) := by
  dsimp only
  rw [orderedFKWeightedEvent_eq_average,orderedFKWeightedEvent_eq_average]
  apply orderedFKAverage_iso (orderedRectSwapMeshSites n h M) (orderedRectSwapMeshBonds n h M)
  · intro i
    exact Or.inl (orderedRectSwapMesh_incidence n h M i)
  · intro i
    rcases i with i|i <;> rfl
  · intro w
    have hConn := orderedRectSwapMesh_connection n h M w x y
    by_cases hx : fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (w ∘ orderedRectSwapMeshBonds n h M) x y
    · simpa only [hx,ite_true] using (show (1:ℝ) = if fkIntrinsicConnected
          (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w
          (orderedRectSwapMeshSites n h M x) (orderedRectSwapMeshSites n h M y) then 1 else 0 by
        simp [hConn.mp hx])
    · have hy : ¬fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w
          (orderedRectSwapMeshSites n h M x) (orderedRectSwapMeshSites n h M y) := fun H => hx (hConn.mpr H)
      simp [hx,hy]

end TFIMCKG
