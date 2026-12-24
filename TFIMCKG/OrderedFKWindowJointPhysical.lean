module
public import TFIMCKG.OrderedFKWindowJointQuery
public import TFIMCKG.OrderedFKSingleGoodMesh

/-! Exact common-sample marked counterpart of a finite joint test.
All point tests, finite registered hits, and full-column arms share
one actual marked graph and one good dyadic mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology

variable {V E I : Type} [Fintype V] [Fintype E]
variable [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)]

def orderedFKWindowAtom_circle (s d : E→V) (Q : Finset ℝ)
    (A : OrderedFKWindowAtom V E Q) (w : PoissonIIDMarks ((E⊕V)×ℝ)) : Prop :=
  match A with
  | .pair x y => markedCircleQueries s d Q w x y=true
  | .hit x T => ∃ y∈T,markedCircleQueries s d Q w x y=true
  | .strip H A B => circleMaskedColumnCross s d H A B Q w
  | .clearArm A B => ∃ v,A v ∧ orderedCircleHasNoDeath v w ∧
      circleMaskedColumnCross s d (fun _=>true) (·=v) B Q w

def orderedFKWindowJoint_circle (s d : E→V) (Q : Finset ℝ)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q)
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) : Prop :=
  ∀ i∈S,orderedFKWindowAtom_circle s d Q (A i) w

omit [MeasurableSingletonClass (E⊕V)] in
/-- The window variant uses the single-good-mesh embedding and
the existing exact subdivision invariance for wholly arbitrary
source and terminal columns. No point sample replaces a whole rod. -/
theorem orderedFKWindowColumnCross_eq_at_goodMesh (s d : E→V)
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) (Q : Finset ℝ) (M : ℕ)
    (hW : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (hmono : StrictMono (halfOpenCircleCell M∘circleGraphPhases w Q))
    (hlast : ∀ i,halfOpenCircleCell M (circleGraphPhases w Q i)<Fin.last M) :
    ∀ H A B,meshMaskedColumnCross s d H A B (graphPoissonSampleOpen w.2 M) ↔
      circleMaskedColumnCross s d H A B Q w := by
  let S := circleGraphTimeSet w Q
  let t := circleGraphPhases w Q
  have hsur : Set.range t=S := S.range_orderEmbOfFin rfl
  have hunit (i : Fin S.card) : t i∈Set.Ico (0:ℝ) 1 := by
    have hi : t i∈S := S.orderEmbOfFin_mem rfl i
    rcases Finset.mem_union.mp hi with h|h
    · exact hQ _ h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact hj ▸ hW j
  have hmark (j : Fin w.1) : ∃ i : Fin S.card,t i=(w.2 j).2 := by
    change (w.2 j).2∈Set.range t
    rw [hsur]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  obtain ⟨m,hm,hmax,hcell⟩ := orderedFKUniformPhaseEmbed t hmono hlast
  have hgrid := orderedFKCircleSampleGridBits_eq_marked_at w.2 t hunit hmark m hcell
  let t' := Fin.snoc (α:=fun _=>ℝ) t 1
  let bridge := fun e : E×Fin (S.card+1)=>circleSampleMarkedBits w.2 t' (.inl e.1,e.2)
  let death := fun e : V×Fin (S.card+1)=>circleSampleMarkedBits w.2 t' (.inr e.1,e.2)
  have he : graphPoissonSampleOpen w.2 M=markedOpen (meshMarkedBits m bridge) (meshMarkedBits m death) := by
    unfold graphPoissonSampleOpen
    rw [hgrid]
    rfl
  intro H A B
  rw [he]
  exact meshMaskedColumnCross_iff_phase m hm hmax s d H A B bridge death

theorem orderedFKWindowJoint_eq_at_goodMesh (s d : E→V)
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) (Q : Finset ℝ) (M : ℕ)
    (hW : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (hmono : StrictMono (halfOpenCircleCell M∘circleGraphPhases w Q))
    (hlast : ∀ i,halfOpenCircleCell M (circleGraphPhases w Q i)<Fin.last M)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q) :
    orderedFKWindowJoint_mesh s d Q S A (graphPoissonSampleOpen w.2 M) ↔
      orderedFKWindowJoint_circle s d Q S A w := by
  have hPair := (orderedFKGraphQueries_eq_marked_at_goodMesh s d w Q M hW hQ hmono hlast).2
  have hCross := orderedFKWindowColumnCross_eq_at_goodMesh s d w Q M hW hQ hmono hlast
  have hAtom (R : OrderedFKWindowAtom V E Q) :
      orderedFKWindowAtom_mesh s d Q R (graphPoissonSampleOpen w.2 M) ↔
      orderedFKWindowAtom_circle s d Q R w := by
    cases R with
    | pair x y =>
      simp only [orderedFKWindowAtom_mesh,orderedFKWindowAtom_circle,hPair]
    | hit x T =>
      simp only [orderedFKWindowAtom_mesh,orderedFKWindowAtom_circle,hPair]
    | strip H A B => exact hCross H A B
    | clearArm A B =>
      simp only [orderedFKWindowAtom_mesh,orderedFKWindowAtom_circle,orderedMeshFaceArmAsCross,
        orderedGraphPoissonSample_clear_iff,hCross]
  exact ⟨fun h i hi=>(hAtom (A i)).1 (h i hi),fun h i hi=>(hAtom (A i)).2 (h i hi)⟩

theorem orderedFKWindowJoint_dyadic_eq_at_goodMesh (s d : E→V)
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) (Q : Finset ℝ) (n : ℕ)
    (hW : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (hmono : StrictMono (halfOpenCircleCell (orderedFKDyadicMeshSize n)∘circleGraphPhases w Q))
    (hlast : ∀ i,halfOpenCircleCell (orderedFKDyadicMeshSize n) (circleGraphPhases w Q i)<
      Fin.last (orderedFKDyadicMeshSize n))
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q) :
    orderedFKWindowJoint_dyadic s d Q S A (orderedFKDyadicOpenCode id orderedFKTagIsDeath w) n ↔
      orderedFKWindowJoint_circle s d Q S A w := by
  unfold orderedFKWindowJoint_dyadic
  rw [orderedFKDyadicCodeMeshOpen_physical w hW]
  exact orderedFKWindowJoint_eq_at_goodMesh s d w Q _ hW hQ hmono hlast S A

end TFIMCKG
