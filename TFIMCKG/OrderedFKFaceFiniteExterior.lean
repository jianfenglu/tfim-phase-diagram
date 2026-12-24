module
public import TFIMCKG.OrderedFKFaceFreeComplete
public import TFIMCKG.OrderedFKIntrinsicBoundary

/-! Apply the free continuum face bound, with any strict slack,
uniformly to every positive-mass exterior slice on sufficiently
fine meshes. This is the form needed by the staged annular mesh
exploration; no exchange of conditional Poisson laws is required. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology

variable {E V G : Type*} [Fintype E] [Fintype V] [Fintype G] [Nonempty V]
variable [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)]

local instance (priority := high) orderedFaceMeshEdgeClassical (M : ℕ) :
    DecidableEq (GraphFKEdge V E M) := Classical.decEq _

omit [Fintype E] [Fintype V] [Nonempty V] [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
theorem orderedMeshFaceArmAsCross_mono {M : ℕ} (s d : E → V) (A B : V → Prop)
    {w w' : GraphFKEdge V E M → Bool} (h : w ≤ w')
    (hw : orderedMeshFaceArmAsCross s d A B w) : orderedMeshFaceArmAsCross s d A B w' := by
  rw [orderedMeshFaceArmAsCross_iff_seam] at *
  obtain ⟨x,hA,hClear,y,hB,hConn⟩ := hw
  refine ⟨x,hA,?_,y,hB,fkIntrinsicConnected_mono h hConn⟩
  intro t
  have hh := h (.inr (x,t))
  rw [hClear t] at hh
  cases he : w' (.inr (x,t))
  · exact ((by decide : ¬((true:Bool)≤false)) (he ▸ hh)).elim
  · rfl

def orderedMeshFaceFailureIndicator {M : ℕ} (s d : E → V) (A B : V → Prop)
    (w : GraphFKEdge V E M → Bool) : ℝ :=
  if ¬orderedMeshFaceArmAsCross s d A B w then 1 else 0

omit [Fintype E] [Fintype V] [Nonempty V] [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
private theorem orderedMeshFaceFailureIndicator_antitone {M : ℕ} (s d : E → V) (A B : V → Prop) :
    Antitone (orderedMeshFaceFailureIndicator (M:=M) s d A B) := by
  intro v w hv
  by_cases hs : orderedMeshFaceArmAsCross s d A B v
  · simp [orderedMeshFaceFailureIndicator,hs,orderedMeshFaceArmAsCross_mono s d A B hv hs]
  · simp only [orderedMeshFaceFailureIndicator,hs,not_false_eq_true,ite_true]
    split <;> norm_num

omit [Nonempty V] [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
theorem orderedFKFace_failure_le_free
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g)
    (A B : V → Prop) (M : ℕ)
    (p q : G → GraphFKVertex V M) (L : G → ℝ) (hL : ∀ e, 0 ≤ L e) (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (Sum.elim (graphFKSrc s) p) (Sum.elim (graphFKDst d) q)
      (Sum.elim (graphFKCoupling M J g) L)) b) :
    finiteSliceMean (fkBoundarySliceWeight
      (Sum.elim (graphFKSrc s) p) (Sum.elim (graphFKDst d) q)
      (Sum.elim (graphFKCoupling M J g) L))
      (fun w => orderedMeshFaceFailureIndicator s d A B w.1) b ≤
      orderedMeshFaceArmFailure s d J g A B M := by
  let src := Sum.elim (graphFKSrc s) p
  let dst := Sum.elim (graphFKDst d) q
  let K : GraphFKEdge V E M ⊕ G → ℝ := Sum.elim (graphFKCoupling M J g) L
  have hK (f) : 0 ≤ K f := by
    rcases f with f|f
    · exact graphFKCoupling_nonneg M J g hg hJ f
    · exact hL f
  have h := orderedFKIntrinsicSlice_decreasing_le_free src dst K hK b hb
    (orderedMeshFaceFailureIndicator s d A B) (orderedMeshFaceFailureIndicator_antitone s d A B)
    (fun x => by unfold orderedMeshFaceFailureIndicator; split <;> norm_num)
  have he : (fun x : GraphFKEdge V E M → Bool => if ¬orderedMeshFaceArmAsCross s d A B x then (1:ℝ) else 0) =
      orderedMeshFaceFailureIndicator s d A B := by
    funext x
    by_cases h : orderedMeshFaceArmAsCross s d A B x <;> simp [orderedMeshFaceFailureIndicator,h]
  unfold orderedMeshFaceArmFailure
  rw [he]
  exact h

/-- The eventual threshold is uniform over all exterior slices. -/
theorem orderedFKFace_failure_eventually_exterior
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g)
    (A B : V → Prop) (u : ℝ)
    (hu : orderedCircleFaceArmFailure s d J hJ g hg.le A B < u) :
    ∀ᶠ M : ℕ in atTop, ∀ (p q : G → GraphFKVertex V M) (L : G → ℝ), (∀ g, 0 ≤ L g) →
      ∀ b : G → Bool,
      0 < finiteSlicePartition (fkBoundarySliceWeight
        (Sum.elim (graphFKSrc s) p) (Sum.elim (graphFKDst d) q)
        (Sum.elim (graphFKCoupling M J g) L)) b →
      finiteSliceMean (fkBoundarySliceWeight (Sum.elim (graphFKSrc s) p)
        (Sum.elim (graphFKDst d) q) (Sum.elim (graphFKCoupling M J g) L))
        (fun w => orderedMeshFaceFailureIndicator s d A B w.1) b ≤ u := by
  have h := (tendsto_order.mp (orderedMeshFaceArmFailure_tendsto s d J hJ g hg A B)).2 u hu
  filter_upwards [h] with M hM
  intro p q L hL b hb
  exact (orderedFKFace_failure_le_free s d J hJ g hg A B M p q L hL b hb).trans hM.le

end TFIMCKG
