module
public import TFIMCKG.OrderedAnnulusFootprintEdges
public import TFIMCKG.OrderedAnnulusCutoffFirstLayer
public import TFIMCKG.OrderedAnnulusCutoffWindows
public import TFIMCKG.OrderedAnnulusPhysicalContact

/-! Full fixed-mesh intrinsic contact joining of the original
annular proof, with actual incoming bonds and original time-window
lengths. All successful paths are supported in the annulus plus the
two designated incoming windows. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

local instance (priority := high) orderedAnnulusCompleteCutoffDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

theorem orderedAnnulusContactJoin_cutoff {n h j M w p l pad step y₀ : ℕ}
    {G : Type*} [Fintype G]
    (hj : 0 < j) (hl : l < 2*j)
    (hp₀_1 : 0 < orderedAnnulusFaceOffset j p) (hp₁ : 0 < orderedAnnulusFaceOffset j (p+l))
    (hpad : pad+pad ≤ 2*j) (hstep : 0 < step)
    (hy₀ : 0 < y₀) (hy : y₀+h < w) (hw₀ : 1 < w) (hw : w ≤ j)
    (x₁ x₂ : Fin (n+1)) (y : Fin (h+1))
    (hStep : x₂.val = x₁.val+step) (hleft : x₁.val < pad) (hright : n < x₁.val+pad)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (c : OrderedAnnulusCutoff j M w K g)
    (hCarrier : c.carrier = orderedAnnulusLocalFootprint j w p l (pad+step+n))
    (s d : G → OrderedSquareMeshVertex j M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (ext : G → Bool)
    (hExt : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d) (orderedAnnulusCutoffSum c J)) ext)
    (U T : OrderedSquareMeshVertex j M → Prop) (I₁ I₂ : Finset (Fin (M+1)))
    (hU : ∀ t ∈ I₁, U (orderedAnnulusFaceSite j (orderedAnnulusFaceIndex j p)
      (orderedAnnulusFaceOffset j p) 0,t))
    (hT : ∀ t ∈ I₂, T (orderedAnnulusFaceSite j (orderedAnnulusFaceIndex j (p+l))
      (orderedAnnulusFaceOffset j (p+l)) 0,t))
    (r ζ : ℝ) (hζ : 0 ≤ ζ) (hr : Real.exp (-ζ*(step:ℝ)) ≤ r)
    (hRef : r ≤ orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (M:=M) (@orderedRectBondSrc n h))
        (graphFKDst (M:=M) (@orderedRectBondDst n h)) (graphFKCoupling M (fun _ => K) g))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        a' ((x₁,y),0) ((x₂,y),0))) :

    let a := orderedAnnulusFaceOffset j p
    let b := orderedAnnulusFaceOffset j (p+l)
    let q₀ := orderedAnnulusFaceIndex j p
    let q₁ := orderedAnnulusFaceIndex j (p+l)
    let e₀ := orderedAnnulusInwardBond j q₀ a (Nat.mod_lt _ (by omega))
    let e₁ := orderedAnnulusInwardBond j q₁ b (Nat.mod_lt _ (by omega))
    let S₁ := orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e₀ I₁
    let S₂ := orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e₁ I₂
    Disjoint S₁ S₂ → S₁ ∪ S₂ ⊆ c.add →
    ((1-Real.exp (-K))*((I₁.card:ℝ)/((M:ℝ)+1))) *
      ((1-Real.exp (-K))*((I₂.card:ℝ)/((M:ℝ)+1))) *
      (Real.exp (-4*g) *
        (orderedAnnulusLineRate K g w *
          ((orderedAnnulusLineRate K g (pad+step)^4 * Real.exp (-ζ*((2*(y₀+y.val):ℕ):ℝ))) *
          Real.exp (-ζ*(l:ℝ))) * orderedAnnulusLineRate K g w)) ≤
    orderedFKWeightedEvent
      (fun z => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusCutoffSum c J) (z,ext))
      (fun a' => ∃ u v, U u ∧ T v ∧
        fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
          (orderedAnnulusLocalContactMask w c.carrier (S₁ ∪ S₂) a') u v) := by
  intro a b q₀ q₁ e₀ e₁ S₁ S₂ hD haAdd
  let Z := c.carrier
  have hz : y₀+y.val < w := by have := y.isLt; omega
  have hLoc : orderedAnnulusLocalRouteSupport j w Z p l (pad+step+n) (y₀+y.val) :=
    by
      change orderedAnnulusLocalRouteSupport j w c.carrier p l _ _
      rw [hCarrier]
      exact orderedAnnulusLocalFootprint_route hj hl hw hz
  obtain ⟨hZ₀,hZ₁⟩ := orderedAnnulusLocalRouteSupport_endpoint Z hj hl hLoc
  let p₀ := orderedAnnulusLineRate K g w *
    ((orderedAnnulusLineRate K g (pad+step)^4 * Real.exp (-ζ*((2*(y₀+y.val):ℕ):ℝ))) *
    Real.exp (-ζ*(l:ℝ))) * orderedAnnulusLineRate K g w
  have hp₀ : 0 ≤ p₀ := by
    unfold p₀
    exact mul_nonneg (mul_nonneg (orderedAnnulusLineRate_nonneg hK _)
      (mul_nonneg (mul_nonneg (pow_nonneg (orderedAnnulusLineRate_nonneg hK _) _) (Real.exp_pos _).le)
        (Real.exp_pos _).le)) (orderedAnnulusLineRate_nonneg hK _)
  have hRate := orderedAnnulusFirstLayer_cutoff hj hl hp₀_1 hp₁ hpad hstep hy₀ hy hw₀ hw
    x₁ x₂ y hStep hleft hright K g hK hg c s d J hJ ext hExt hLoc hZ₀ hZ₁ r ζ hζ hr hRef
  let V := OrderedRectSite (2*j) (2*j)
  let E := OrderedRectBond (2*j) (2*j)
  let x := orderedAnnulusFaceSite j q₀ a 1
  let y' := orderedAnnulusFaceSite j q₁ b 1
  let S := orderedAnnulusRectSrc s
  let D := orderedAnnulusRectDst d
  let Q := orderedAnnulusCutoffSum c J
  let W := fun z => fkBoundarySliceWeight S D Q (z,ext)
  have hQ (e : OrderedSquareMeshEdge j M ⊕ G) : 0 ≤ Q e := by
    rcases e with e|e
    · exact c.nonneg e
    · exact hJ e
  have hMid : p₀ ≤ orderedFKWeightedEvent W (fun z =>
      fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusLocalContactMask w Z (S₁ ∪ S₂) z) (x,0) (y',0)) := by
    apply hRate.trans
    apply orderedFKWeightedEvent_mono W (fun _ => fkFreeBondMarginal_nonneg S D Q hQ _)
    intro z hz
    rw [orderedAnnulusFaceSite_seam j M q₀ a 1,orderedAnnulusFaceSite_seam j M q₁ b 1]
    exact fkIntrinsicConnected_mono (orderedAnnulusLocalContactMask_ge w Z (S₁ ∪ S₂) z) hz
  have hInc₀ : (orderedRectBondSrc e₀ = orderedAnnulusFaceSite j q₀ a 0 ∧
      orderedRectBondDst e₀ = orderedAnnulusFaceSite j q₀ a 1) ∨
      (orderedRectBondDst e₀ = orderedAnnulusFaceSite j q₀ a 0 ∧
        orderedRectBondSrc e₀ = orderedAnnulusFaceSite j q₀ a 1) :=
    orderedAnnulusInwardBond_incidence j q₀ a (Nat.mod_lt _ (by omega))
  have hInc₁ : (orderedRectBondSrc e₁ = orderedAnnulusFaceSite j q₁ b 0 ∧
      orderedRectBondDst e₁ = orderedAnnulusFaceSite j q₁ b 1) ∨
      (orderedRectBondDst e₁ = orderedAnnulusFaceSite j q₁ b 0 ∧
        orderedRectBondSrc e₁ = orderedAnnulusFaceSite j q₁ b 1) :=
    orderedAnnulusInwardBond_incidence j q₁ b (Nat.mod_lt _ (by omega))
  refine @orderedAnnulusTwoBridgeWindows_cutoff E V G inferInstance inferInstance inferInstance M
    orderedRectBondSrc orderedRectBondDst (fun _ => K) (fun _ => hK) g hg s d Q hQ ext hExt
    _ (orderedAnnulusLocalContactMask_mono w Z (S₁ ∪ S₂)) U T
    (orderedAnnulusFaceSite j q₀ a 0) x (orderedAnnulusFaceSite j q₁ b 0) y'
    e₀ e₁ I₁ I₂ hD hInc₀ hInc₁ hU hT ?_ ?_ p₀ hp₀ hMid
  · intro z e he ho
    rcases Finset.mem_union.mp he with hS|hC
    · exact orderedAnnulusLocalContactMask_preserves w Z _ z e hS ho
    · rcases Finset.mem_union.mp hC with hX|hY
      · obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hX
        exact orderedAnnulusLocalContactMask_preserves_rod hp₀_1 (Nat.mod_lt _ (by omega)) hw₀ hw
          Z (hZ₀ 1 hw₀) _ z t ho
      · obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hY
        exact orderedAnnulusLocalContactMask_preserves_rod hp₁ (Nat.mod_lt _ (by omega)) hw₀ hw
          Z (hZ₁ 1 hw₀) _ z t ho
  · intro e he
    change c.weight e = _
    apply c.agree
    rcases Finset.mem_union.mp he with hS|hC
    · apply Or.inr
      apply haAdd
      have h := Finset.mem_union.mp hS
      exact h.elim (Finset.mem_union_left S₂) (Finset.mem_union_right S₁)
    · apply Or.inl
      rcases Finset.mem_union.mp hC with hX|hY
      · obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hX
        have hi := orderedAnnulusFreshColumn_fit (j:=j) (M:=M) (w:=w) (q:=q₀)
          hp₀_1 (Nat.mod_lt _ (by omega)) hw₀ hw
        exact ⟨⟨hi,hi⟩,hZ₀ 1 hw₀,hZ₀ 1 hw₀⟩
      · obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hY
        have hi := orderedAnnulusFreshColumn_fit (j:=j) (M:=M) (w:=w) (q:=q₁)
          hp₁ (Nat.mod_lt _ (by omega)) hw₀ hw
        exact ⟨⟨hi,hi⟩,hZ₁ 1 hw₀,hZ₁ 1 hw₀⟩

end TFIMCKG
