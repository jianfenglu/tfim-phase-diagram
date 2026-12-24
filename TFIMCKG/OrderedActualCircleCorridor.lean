module
public import TFIMCKG.OrderedCorridorConnectivity

/-! Exact marked Poisson counterpart of exposed-face gluing. Each
entry and intermediate bridge is an actual Poisson mark, and an
observation at time zero remains the original physical query. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type*}

def orderedCircleHasNoDeath (x : V) (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) : Prop :=
  ∀ j : Fin w.1, (w.2 j).1 ≠ Sum.inr x

def orderedCircleHasBridgeIn (e : E) (I : Set ℝ) (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) : Prop :=
  ∃ j : Fin w.1, (w.2 j).1 = Sum.inl e ∧ (w.2 j).2 ∈ I

def orderedCircleMaskedBonds (H : E → Bool) (Q : Finset ℝ) (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) :
    GraphFKEdge V E (circleGraphTimeSet w Q).card → Bool :=
  maskedGraphMesh H (graphPoissonMarkedOpen w.2 (Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1))

def orderedCircleMaskedSeamConnected (s d : E → V) (H : E → Bool) (Q : Finset ℝ)
    (x y : V) (u v : ℝ) (hu : u ∈ Q) (hv : v ∈ Q) (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) : Prop :=
  fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) (orderedCircleMaskedBonds H Q w)
    (x,(circleGraphTimeIndex w Q u hu).castSucc) (y,(circleGraphTimeIndex w Q v hv).castSucc)

theorem orderedCircleHasNoDeath_clear (H : E → Bool) (Q : Finset ℝ)
    (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) (x : V) (hx : orderedCircleHasNoDeath x w) :
    orderedMeshClearColumn (orderedCircleMaskedBonds H Q w) x := by
  intro i
  change !(circleSampleMarkedBits w.2
    (Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1) (.inr x,i)) = true
  have hn : ¬∃ j : Fin w.1, (w.2 j).1 = Sum.inr x ∧
      (w.2 j).2 = Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1 i :=
    fun ⟨j,hj,_⟩ => hx j hj
  simp [circleSampleMarkedBits,hn]

theorem orderedCircleHasBridgeIn_phase (H : E → Bool) (Q : Finset ℝ)
    (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) (e : E) (I : Set ℝ)
    (hH : H e = true) (he : orderedCircleHasBridgeIn e I w) :
    orderedMeshBridgeIn (orderedCircleMaskedBonds H Q w) e
      {i | Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1 i ∈ I} := by
  obtain ⟨j,hj,hjI⟩ := he
  have hm : (w.2 j).2 ∈ circleGraphTimeSet w Q :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hr : Set.range (circleGraphPhases w Q) = (circleGraphTimeSet w Q : Set ℝ) :=
    (circleGraphTimeSet w Q).range_orderEmbOfFin rfl
  obtain ⟨i,hi⟩ := hr.symm ▸ (show (w.2 j).2 ∈ (circleGraphTimeSet w Q : Set ℝ) from hm)
  have hphase : Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1 i.castSucc = (w.2 j).2 := by
    simpa only [Fin.snoc_castSucc] using hi
  refine ⟨i.castSucc,?_ ,?_⟩
  · change Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1 i.castSucc ∈ I
    rwa [hphase]
  · change (H e && circleSampleMarkedBits w.2
        (Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1) (.inl e,i.castSucc)) = true
    rw [hH,Bool.true_and]
    simp [circleSampleMarkedBits]
    exact ⟨j,hj,hi.symm⟩

/-- The actual observed seam spin is reached as soon as the specified
fresh contact bridge and stack of clear columns are realized. The
top contact may suffer deaths; only its already exposed contact
times need to lie in the original target cluster. -/
theorem orderedActualCircleExposedCorridor_seam {k : ℕ}
    (s d : E → V) (H : E → Bool) (Q : Finset ℝ) (w : PoissonIIDMarks ((E ⊕ V) × ℝ))
    (site : ℕ → V) (edge : ℕ → E)
    (hclear : ∀ j ≤ k, orderedCircleHasNoDeath (site j) w)
    (hEdge : ∀ j < k,
      (s (edge j) = site j ∧ d (edge j) = site (j+1)) ∨
      (s (edge j) = site (j+1) ∧ d (edge j) = site j))
    (hMask : ∀ j < k, H (edge j) = true)
    (hopen : ∀ j < k, orderedCircleHasBridgeIn (edge j) Set.univ w)
    (entry : E) (x y : V) (C : Set ℝ) (v : ℝ) (hv : v ∈ Q) (h0 : (0:ℝ) ∈ Q)
    (hEntry : (s entry = site k ∧ d entry = x) ∨ (s entry = x ∧ d entry = site k))
    (hMEntry : H entry = true)
    (hContact : ∀ t : Fin ((circleGraphTimeSet w Q).card+1),
      Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1 t ∈ C →
      fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) (orderedCircleMaskedBonds H Q w)
        (x,t) (y,(circleGraphTimeIndex w Q v hv).castSucc))
    (hNew : orderedCircleHasBridgeIn entry C w) :
    orderedCircleHasNoDeath (site 0) w ∧
      orderedCircleMaskedSeamConnected s d H Q (site 0) y 0 v h0 hv w := by
  let ω := orderedCircleMaskedBonds H Q w
  let L := (circleGraphTimeSet w Q).card
  let C' : Set (Fin (L+1)) := {i | Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1 i ∈ C}
  have hC (j) (hj : j ≤ k) := orderedCircleHasNoDeath_clear H Q w (site j) (hclear j hj)
  have hB (j) (hj : j < k) : ∃ t, ω (.inl (edge j,t)) = true := by
    obtain ⟨t,_,ht⟩ := orderedCircleHasBridgeIn_phase H Q w (edge j) Set.univ (hMask j hj) (hopen j hj)
    exact ⟨t,ht⟩
  have he : orderedMeshBridgeIn ω entry C' := orderedCircleHasBridgeIn_phase H Q w entry C hMEntry hNew
  have h := (orderedMeshExposedCorridor_seam s d ω site edge hC hEdge hB entry x C'
    (y,(circleGraphTimeIndex w Q v hv).castSucc) hEntry hContact he).2
  refine ⟨hclear 0 (Nat.zero_le _),?_⟩
  exact Relation.EqvGen.trans _ (site 0,0) _
    (Relation.EqvGen.symm _ _ (orderedMeshClearColumn_seam s d ω _ (hC _ (Nat.zero_le _))
      (circleGraphTimeIndex w Q 0 h0).castSucc)) h

end TFIMCKG
