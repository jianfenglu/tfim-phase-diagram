module
public import TFIMCKG.OrderedFKFiniteMarkedProbability

/-! Finitely many actual tagged marks are inserted on the same
time/spatial graph. A common sufficiently fine mesh charges at
most one extra component for each inserted mark, even though some
marked cells may coincide on coarse meshes. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical BigOperators NNReal Topology

section Graph
variable {V E : Type} [Fintype V]

theorem orderedFKClusterCount_antitone (s d : E→V) (a b : E→Bool) (hab : a≤b) :
    Fintype.card (Quotient (fkClusterSetoid s d b))≤
      Fintype.card (Quotient (fkClusterSetoid s d a)) := by
  let π : Quotient (fkClusterSetoid s d a)→Quotient (fkClusterSetoid s d b) :=
    Quotient.map id (fun _ _ h=>fkIntrinsicConnected_mono hab h)
  apply Fintype.card_le_of_surjective π
  intro y
  refine Quotient.inductionOn y ?_
  intro x
  exact ⟨Quotient.mk _ x,rfl⟩

def orderedFKOpenMarkCellSet (b : E→Bool) (D : Finset E) : E→Bool :=
  fun e=>if e∈D then true else b e

theorem orderedFKClusterCount_openMarkCellSet (s d : E→V) (b : E→Bool) (D : Finset E) :
    Fintype.card (Quotient (fkClusterSetoid s d b))≤
      Fintype.card (Quotient (fkClusterSetoid s d (orderedFKOpenMarkCellSet b D)))+D.card := by
  induction D using Finset.induction_on with
  | empty =>
    rw [show orderedFKOpenMarkCellSet b ∅=b by funext e; simp [orderedFKOpenMarkCellSet]]
    simp
  | insert e D he ih =>
    have hfun : orderedFKOpenMarkCellSet b (insert e D)=Function.update (orderedFKOpenMarkCellSet b D) e true := by
      funext i
      by_cases h : i=e
      · subst i; simp [orderedFKOpenMarkCellSet]
      · simp [orderedFKOpenMarkCellSet,h,Function.update_of_ne h]
    rw [hfun,Finset.card_insert_of_notMem he]
    have h := fkClusterCount_open_ge (src:=s) (dst:=d) (orderedFKOpenMarkCellSet b D) e
    omega

end Graph

section Marks
variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]

def orderedFKMarkMeshEdge (M : ℕ) (z : (E⊕V)×ℝ) : GraphFKEdge V E M :=
  match z.1 with
  | .inl e => .inl (e,halfOpenCircleCell M z.2)
  | .inr x => .inr (x,halfOpenCircleCell M z.2)

theorem orderedCircleSampleGridBits_true_iff {n M : ℕ}
    (z : Fin n→(E⊕V)×ℝ) (c : (E⊕V)×Fin (M+1)) :
    circleSampleGridBits z M c=true ↔
      ∃ j : Fin n,(z j).1=c.1 ∧ halfOpenCircleCell M (z j).2=c.2 := by
  unfold circleSampleGridBits markAllocationCounts
  rw [decide_eq_true_eq,Finset.card_pos]
  simp [Finset.Nonempty,markedPoissonCircleCell,Prod.ext_iff]

theorem orderedFKMesh_open_le_after_inserting {n m : ℕ}
    (old : Fin n→(E⊕V)×ℝ) (new : Fin m→(E⊕V)×ℝ)
    (M : ℕ) :
    graphPoissonSampleOpen old M ≤ orderedFKOpenMarkCellSet (graphPoissonSampleOpen (Fin.append old new) M)
      (Finset.univ.image (fun j=>orderedFKMarkMeshEdge M (new j))) := by
  let D := Finset.univ.image (fun j=>orderedFKMarkMeshEdge M (new j))
  intro e
  by_cases hD : e∈D
  · simp [orderedFKOpenMarkCellSet,hD,D]
  · rw [orderedFKOpenMarkCellSet,if_neg hD]
    have he (p : (E⊕V)×Fin (M+1))
        (hp : (match p.1 with | .inl u=>Sum.inl (u,p.2) | .inr v=>Sum.inr (v,p.2))=e) :
        circleSampleGridBits old M p = circleSampleGridBits (Fin.append old new) M p := by
      apply Bool.eq_iff_iff.mpr
      rw [orderedCircleSampleGridBits_true_iff,orderedCircleSampleGridBits_true_iff]
      constructor
      · rintro ⟨j,hj,ht⟩
        exact ⟨Fin.castAdd m j,by simpa,by simpa⟩
      · rintro ⟨j,hj,ht⟩
        induction j using Fin.addCases with
        | left j => exact ⟨j,by simpa using hj,by simpa using ht⟩
        | right j =>
          have hj' : (new j).1=p.1 := by simpa using hj
          have ht' : halfOpenCircleCell M (new j).2=p.2 := by simpa using ht
          have hEq : orderedFKMarkMeshEdge M (new j)=e := by
            rw [← hp]
            unfold orderedFKMarkMeshEdge
            rw [hj',ht']
          exact (hD (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hEq⟩)).elim
    cases e with
    | inl p =>
      change circleSampleGridBits old M (.inl p.1,p.2) ≤
        circleSampleGridBits (Fin.append old new) M (.inl p.1,p.2)
      rw [he (.inl p.1,p.2) rfl]
    | inr p =>
      change (!(circleSampleGridBits old M (.inr p.1,p.2))) ≤
        (!(circleSampleGridBits (Fin.append old new) M (.inr p.1,p.2)))
      rw [he (.inr p.1,p.2) rfl]

theorem orderedFKMesh_inserting_marks_clusterCount {n m : ℕ}
    (s d : E→V) (old : Fin n→(E⊕V)×ℝ) (new : Fin m→(E⊕V)×ℝ) (M : ℕ) :
    graphMeshClusters M s d (graphPoissonSampleOpen (Fin.append old new) M)≤
      graphMeshClusters M s d (graphPoissonSampleOpen old M)+m := by
  let D := Finset.univ.image (fun j=>orderedFKMarkMeshEdge M (new j))
  have hcard : D.card≤m := by
    simpa [D] using (Finset.card_image_le (s:=(Finset.univ : Finset (Fin m)))
      (f:=fun j=>orderedFKMarkMeshEdge M (new j)))
  have hOpen := orderedFKMesh_open_le_after_inserting old new M
  unfold graphMeshClusters
  have h1 := orderedFKClusterCount_openMarkCellSet (graphFKSrc s) (graphFKDst d)
    (graphPoissonSampleOpen (Fin.append old new) M) D
  have h2 := orderedFKClusterCount_antitone (graphFKSrc s) (graphFKDst d) _ _ hOpen
  exact h1.trans (Nat.add_le_add h2 hcard)

/-- Same-volume continuum insertion via exact eventual stability on one
mesh, with no independence or no-collision assumption on the meshes.
The two stability statements retain their own exact continuum counts. -/
theorem orderedFKCircle_inserting_marks_clusterCount
    (s d : E→V) (old new : PoissonIIDMarks ((E⊕V)×ℝ)) (Q : Finset ℝ)
    (hOld : ∀ᶠ M : ℕ in atTop,
      graphMeshClusters M s d (graphPoissonSampleOpen old.2 M)=circleGraphMarkedClusters s d Q old)
    (hBoth : ∀ᶠ M : ℕ in atTop,
      graphMeshClusters M s d (graphPoissonSampleOpen (Fin.append old.2 new.2) M)=
      circleGraphMarkedClusters s d Q ⟨old.1+new.1,Fin.append old.2 new.2⟩) :
    circleGraphMarkedClusters s d Q ⟨old.1+new.1,Fin.append old.2 new.2⟩≤
      circleGraphMarkedClusters s d Q old+new.1 := by
  obtain ⟨M,hM,hMp⟩ := (hOld.and hBoth).exists
  simpa only [hM,hMp] using orderedFKMesh_inserting_marks_clusterCount s d old.2 new.2 M

end Marks
end TFIMCKG
