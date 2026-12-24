module
public import TFIMCKG.OrderedFKExposedFaceTrial
public import TFIMCKG.OrderedAnnulusEmbeddedRate

/-! A finite-energy corner connector on the literal rectangular
grid: clear columns and spatial bridges yield the horizontal and
vertical parts of the L-shaped seam walk. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedRectCorner_seam_connected {n h M : ℕ}
    (w : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → Bool)
    (hClear : ∀ x, orderedMeshClearColumn w x)
    (hBridge : ∀ e : OrderedRectBond n h, ∃ t, w (.inl (e,t)) = true) :
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      w (((0,0):OrderedRectSite n h),0) ((Fin.last n,Fin.last h),0) := by
  let s := @orderedRectBondSrc n h
  let d := @orderedRectBondDst n h
  let conn := fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) w
  have hAdj (e : OrderedRectBond n h) : conn (s e,0) (d e,0) := by
    obtain ⟨t,ht⟩ := hBridge e
    exact Relation.EqvGen.trans _ _ _
      (orderedMeshClearColumn_seam s d w _ (hClear _) t)
      (Relation.EqvGen.trans _ _ _
        (orderedMeshBridge_connect s d w e (s e) (d e) (Or.inl ⟨rfl,rfl⟩) t ht)
        (Relation.EqvGen.symm _ _ (orderedMeshClearColumn_seam s d w _ (hClear _) t)))
  have hH (i : ℕ) (hi : i ≤ n) :
      conn (((0,0):OrderedRectSite n h),0) ((⟨i,by omega⟩,0),0) := by
    induction i with
    | zero => exact Relation.EqvGen.refl _
    | succ i ih =>
      have hi' : i < n := by omega
      let e : OrderedRectBond n h := .inl (⟨i,hi'⟩,0)
      exact Relation.EqvGen.trans _ _ _ (ih hi'.le) (hAdj e)
  have hV (j : ℕ) (hj : j ≤ h) :
      conn ((Fin.last n,0),0) ((Fin.last n,⟨j,by omega⟩),0) := by
    induction j with
    | zero => exact Relation.EqvGen.refl _
    | succ j ih =>
      have hj' : j < h := by omega
      let e : OrderedRectBond n h := .inr (Fin.last n,⟨j,hj'⟩)
      exact Relation.EqvGen.trans _ _ _ (ih hj'.le) (hAdj e)
  exact Relation.EqvGen.trans _ _ _ (hH n le_rfl) (hV h le_rfl)

/-- The rectangular junction uses only a fixed finite number of
clear columns and bridge requirements. Its rate is independent of
the clock discretization and of the length of the long side chains. -/
theorem orderedRectCorner_free_rate {n h M : ℕ}
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    Real.exp (-2*g*(Fintype.card (OrderedRectSite n h):ℝ)) *
      (1-Real.exp (-K))^Fintype.card (OrderedRectBond n h) ≤
    orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (M:=M) (@orderedRectBondSrc n h))
        (graphFKDst (M:=M) (@orderedRectBondDst n h)) (graphFKCoupling M (fun _ => K) g))
      (fun w => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        w (((0,0):OrderedRectSite n h),0) ((Fin.last n,Fin.last h),0)) := by
  classical
  let V := OrderedRectSite n h
  let E := OrderedRectBond n h
  let s := @orderedRectBondSrc n h
  let d := @orderedRectBondDst n h
  let J : E → ℝ := fun _ => K
  let H : GraphFKEdge V E M → ℝ := graphFKCoupling M J g
  let I : E → Finset (Fin (M+1)) := fun _ => Finset.univ
  let mass := orderedFKEventMass (graphFKSrc s) (graphFKDst d) H
  let Z := fkFreePartition (graphFKSrc s) (graphFKDst d) H
  have hH := graphFKCoupling_nonneg M J g hg (fun _ => hK) (V := V)
  have hZ : 0 < Z := fkFreePartition_pos _ _ _ hH
  have h := orderedMeshCorridor_success_trial M s d J g (fun _ => hK) hg Finset.univ Finset.univ I
    (fun _ => True) (fun _ _ _ _ => Iff.rfl)
  have hTrue : mass (fun _ => True) = Z := by
    simp only [mass,orderedFKEventMass,ite_true,Z,fkFreePartition]
  have hRate : orderedMeshCorridorRate M (Finset.univ : Finset V) (Finset.univ : Finset E) I J g =
      Real.exp (-2*g*(Fintype.card V:ℝ)) * (1-Real.exp (-K))^Fintype.card E := by
    have hN : 0 < (M:ℝ)+1 := by positivity
    unfold orderedMeshCorridorRate I J
    simp [Nat.cast_add,Nat.cast_one,div_self hN.ne']
  rw [hRate] at h
  change _ * mass (fun _ => True) ≤ mass _ at h
  rw [hTrue] at h
  unfold orderedFKWeightedEvent
  apply (le_div_iff₀ hZ).mpr
  apply h.trans
  apply orderedFKEventMass_mono _ _ _ hH
  intro w hw
  apply orderedRectCorner_seam_connected
  · intro x
    exact hw.2.1 x (Finset.mem_univ _)
  · intro e
    obtain ⟨t,_,ht⟩ := hw.2.2 e (Finset.mem_univ _)
    exact ⟨t,ht⟩

end TFIMCKG
