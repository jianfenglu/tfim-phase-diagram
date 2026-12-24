module
public import TFIMCKG.OrderedFKRectFaceComplete

/-! Exact event-level common-sample stabilization for exposed-face
arms. Requiring a completely clear starting column makes a source at
time zero equivalent to a whole-column connection, while the target
may be reached at any clock. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators NNReal Topology

variable {V E : Type*} [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)]

def orderedMeshFaceArmAsCross {M : ℕ} (s d : E → V) (A B : V → Prop)
    (w : GraphFKEdge V E M → Bool) : Prop :=
  ∃ x, A x ∧ orderedMeshClearColumn w x ∧
    meshMaskedColumnCross s d (fun _ => true) (· = x) B w

def orderedCircleFaceArmAsCross (s d : E → V) (A B : V → Prop)
    (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) : Prop :=
  ∃ x, A x ∧ orderedCircleHasNoDeath x w ∧
    circleMaskedColumnCross s d (fun _ => true) (· = x) B ∅ w

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] in
theorem orderedGraphPoissonSample_clear_iff (M : ℕ) (x : V)
    (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) :
    orderedMeshClearColumn (graphPoissonSampleOpen w.2 M) x ↔ orderedCircleHasNoDeath x w := by
  have hBit (t : Fin (M+1)) : circleSampleGridBits w.2 M (.inr x,t) = true ↔
      ∃ j : Fin w.1, (w.2 j).1 = Sum.inr x ∧ halfOpenCircleCell M (w.2 j).2 = t := by
    unfold circleSampleGridBits markAllocationCounts
    rw [decide_eq_true_eq,Finset.card_pos]
    simp [Finset.Nonempty,markedPoissonCircleCell,Prod.ext_iff]
  unfold orderedMeshClearColumn orderedCircleHasNoDeath
  have hEq (t : Fin (M+1)) :
      graphPoissonSampleOpen w.2 M (.inr (x,t)) = true ↔
        ¬∃ j : Fin w.1, (w.2 j).1 = Sum.inr x ∧ halfOpenCircleCell M (w.2 j).2 = t := by
    change (!circleSampleGridBits w.2 M (.inr x,t)) = true ↔ _
    rw [← hBit t]
    cases circleSampleGridBits w.2 M (.inr x,t) <;> simp
  constructor
  · intro h j hj
    exact (hEq _).mp (h (halfOpenCircleCell M (w.2 j).2)) ⟨j,hj,rfl⟩
  · intro h t
    apply (hEq t).mpr
    rintro ⟨j,hj,_⟩
    exact h j hj

/-- Actual exposed-face arms stabilize on the common marked sample,
including both the intrinsic crossing and the entire-column condition. -/
theorem orderedGraphPoissonSample_faceArm_eventually (s d : E → V) (A B : V → Prop)
    (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1) :
    ∀ᵐ w ∂markedPoissonCircleLaw r p, ∀ᶠ M : ℕ in atTop,
      orderedMeshFaceArmAsCross s d A B (graphPoissonSampleOpen w.2 M) ↔
      orderedCircleFaceArmAsCross s d A B w := by
  have hAll : ∀ᵐ w ∂markedPoissonCircleLaw r p, ∀ x : V, ∀ᶠ M : ℕ in atTop,
      meshMaskedColumnCross s d (fun _ => true) (· = x) B (graphPoissonSampleOpen w.2 M) ↔
      circleMaskedColumnCross s d (fun _ => true) (· = x) B ∅ w := by
    rw [ae_all_iff]
    intro x
    exact graphPoissonSample_strip_eventually s d (fun _ => true) (· = x) B r p hp ∅ (by simp)
  filter_upwards [hAll] with w hw
  rw [← Filter.eventually_all] at hw
  filter_upwards [hw] with M hM
  unfold orderedMeshFaceArmAsCross orderedCircleFaceArmAsCross
  constructor
  · rintro ⟨x,hA,hClear,hCross⟩
    exact ⟨x,hA,(orderedGraphPoissonSample_clear_iff M x w).mp hClear,(hM x).mp hCross⟩
  · rintro ⟨x,hA,hClear,hCross⟩
    exact ⟨x,hA,(orderedGraphPoissonSample_clear_iff M x w).mpr hClear,(hM x).mpr hCross⟩

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] in
theorem orderedMeshFaceArmAsCross_iff_seam {M : ℕ} (s d : E → V) (A B : V → Prop)
    (w : GraphFKEdge V E M → Bool) :
    orderedMeshFaceArmAsCross s d A B w ↔
      ∃ x, A x ∧ orderedMeshClearColumn w x ∧
        ∃ y : GraphFKVertex V M, B y.1 ∧
          fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) w (x,0) y := by
  have hMask : maskedGraphMesh (fun _ => true) w = w := by
    funext a
    cases a <;> simp [maskedGraphMesh]
  constructor
  · rintro ⟨x,hA,hClear,⟨⟨u,t⟩,y,hEq,hB,hPath⟩⟩
    have hEq' : u = x := hEq
    subst u
    rw [hMask] at hPath
    exact ⟨x,hA,hClear,y,hB,Relation.EqvGen.trans _ _ _
      (orderedMeshClearColumn_seam s d w x hClear t) hPath⟩
  · rintro ⟨x,hA,hClear,y,hB,hPath⟩
    rw [← hMask] at hPath
    exact ⟨x,hA,hClear,(x,0),y,rfl,hB,hPath⟩

end TFIMCKG
