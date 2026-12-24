module
public import TFIMCKG.OrderedFKExposedFaceTrial

/-! The final fresh-corridor step of the exposed-face lemma. Once a
finite exposure certifies the indicated contacts, the disjoint
completion trials have a product failure bound in the actual FK law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E C : Type*} [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
theorem orderedMeshCorridorSuccess_support (M : ℕ) (S : Finset V) (F : Finset E)
    (I : E → Finset (Fin (M+1))) :
    orderedFKEventSupport (orderedMeshCorridorSupport M S F I)
      (orderedMeshCorridorSuccess S F I) := by
  intro e he w b
  have hTime (x : V) (hx : x ∈ S) :
      orderedMeshClearColumn (@Function.update _ _ (fun x y => Classical.propDecidable (x = y)) w e b) x ↔ orderedMeshClearColumn w x := by
    have hne : e ∉ orderedMeshTimeCells M E x := fun h => he
      (Finset.mem_biUnion.mpr ⟨.inl x,by simp [hx],h⟩)
    exact (orderedMeshTimeCells_char _ x _).symm.trans
      (((orderedFKEventSupport_allValue (orderedMeshTimeCells M E x) true) e hne w b).trans
        (orderedMeshTimeCells_char _ x _))
  have hBridge (z : E) (hz : z ∈ F) :
      orderedMeshBridgeIn (@Function.update _ _ (fun x y => Classical.propDecidable (x = y)) w e b) z (I z) ↔ orderedMeshBridgeIn w z (I z) := by
    have hne : e ∉ orderedMeshBridgeCells M V z (I z) := fun h => he
      (Finset.mem_biUnion.mpr ⟨.inr z,by simp [hz],h⟩)
    exact (orderedMeshBridgeCells_char _ z (I z) _).symm.trans
      (((orderedFKEventSupport_someOpen (orderedMeshBridgeCells M V z (I z))) e hne w b).trans
        (orderedMeshBridgeCells_char _ z (I z) _))
  exact ⟨fun h => ⟨fun x hx => (hTime x hx).mp (h.1 x hx),
      fun z hz => (hBridge z hz).mp (h.2 z hz)⟩,
    fun h => ⟨fun x hx => (hTime x hx).mpr (h.1 x hx),
      fun z hz => (hBridge z hz).mpr (h.2 z hz)⟩⟩

/-- The proof uses only fresh-support disjointness. In particular
there is no independence assumption about the original FK law. -/
theorem orderedFKMeshExposedFace_noArm_le {M : ℕ}
    (s d : E → V) (J : E → ℝ) (g : ℝ) (hJ : ∀ e, 0 ≤ J e) (hg : 0 < g)
    (D : Finset C) (S : C → Finset V) (F : C → Finset E)
    (I : C → E → Finset (Fin (M+1)))
    (A : (GraphFKEdge V E M → Bool) → Prop)
    (arm : (GraphFKEdge V E M → Bool) → Prop)
    (hRead : ∀ i ∈ D, ∀ e ∈ orderedMeshCorridorSupport M (S i) (F i) (I i),
      orderedFKDoesNotRead A e)
    (hDisjoint : ∀ i ∈ D, ∀ j ∈ D, i ≠ j →
      Disjoint (orderedMeshCorridorSupport M (S i) (F i) (I i))
        (orderedMeshCorridorSupport M (S j) (F j) (I j)))
    (p : ℝ) (hp : p ≤ 1)
    (hpRate : ∀ i ∈ D, p ≤ orderedMeshCorridorRate M (S i) (F i) (I i) J g)
    (hComplete : ∀ i ∈ D, ∀ w, A w → orderedMeshCorridorSuccess (S i) (F i) (I i) w → arm w) :
    orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
        (fun w => A w ∧ ¬arm w) ≤
      (1-p)^D.card * orderedFKEventMass (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) A := by
  let H : GraphFKEdge V E M → ℝ := graphFKCoupling M J g
  let B := fun i => orderedMeshCorridorSuccess (S i) (F i) (I i)
  have hCond (i) (hi : i ∈ D) :
      orderedFKUniformTrial (graphFKSrc s) (graphFKDst d) H
        (orderedMeshCorridorSupport M (S i) (F i) (I i)) (B i) p := by
    intro Q hQ
    exact (mul_le_mul_of_nonneg_right (hpRate i hi)
      (orderedFKEventMass_nonneg _ _ _ (graphFKCoupling_nonneg M J g hg hJ) _)).trans
      (orderedMeshCorridor_success_trial M s d J g hJ hg _ _ _ Q hQ)
  calc
    _ ≤ orderedFKEventMass (graphFKSrc s) (graphFKDst d) H (fun w => A w ∧ ∀ i ∈ D, ¬B i w) := by
      apply orderedFKEventMass_mono _ _ _ (graphFKCoupling_nonneg M J g hg hJ)
      rintro w ⟨hA,hn⟩
      exact ⟨hA,fun i hi hs => hn (hComplete i hi w hA hs)⟩
    _ ≤ (∏ _i ∈ D, (1-p)) * orderedFKEventMass (graphFKSrc s) (graphFKDst d) H A :=
      orderedFKDisjointTrials_none_le _ _ _ A D
        (fun i => orderedMeshCorridorSupport M (S i) (F i) (I i)) B (fun _ => p)
        hRead hDisjoint (fun i _ => orderedMeshCorridorSuccess_support M _ _ _)
        (fun _ _ => hp) hCond
    _ = _ := by rw [Finset.prod_const]

end TFIMCKG
