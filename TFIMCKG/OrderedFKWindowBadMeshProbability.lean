module
public import TFIMCKG.OrderedFKDyadicPairTail

/-! Uniform fixed-window bad-mesh estimate on the actual dyadic carrier.
Different tags may not share a mesh bin; the same tag may not have
a later sibling split within an occupied coarse bin. A separate finite
bin set handles all query cells and the final dummy phase cell. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped Classical BigOperators NNReal ENNReal

variable {Γ : Type}

def orderedFKWindowIntraBad (d : Γ→Bool) (T : Finset Γ) (N : ℕ) :
    Set (OrderedFKDyadicIndex Γ→Bool) :=
  ⋃ a : T,orderedFKDyadicPairTail d a a 1 N

def orderedFKWindowInterBad (d : Γ→Bool) (T : Finset Γ) (N : ℕ) :
    Set (OrderedFKDyadicIndex Γ→Bool) :=
  ⋃ p : T×T,orderedFKDyadicPairEvent d p.1 p.2 0 N

def orderedFKWindowQueryBad (d : Γ→Bool) (T : Finset Γ) (D : Finset ℕ) (N : ℕ) :
    Set (OrderedFKDyadicIndex Γ→Bool) :=
  ⋃ p : T×D,orderedFKCodeOccupied d p.1 N p.2

def orderedFKWindowBadMesh (d : Γ→Bool) (T : Finset Γ) (D : Finset ℕ) (N : ℕ) :
    Set (OrderedFKDyadicIndex Γ→Bool) :=
  orderedFKWindowIntraBad d T N ∪ (orderedFKWindowInterBad d T N ∪ orderedFKWindowQueryBad d T D N)

theorem orderedFKDyadicPairEvent_measurable (d : Γ→Bool) (a b : Γ) (shift n : ℕ) :
    MeasurableSet (orderedFKDyadicPairEvent d a b shift n) := by
  unfold orderedFKDyadicPairEvent
  apply MeasurableSet.iUnion
  intro i
  split
  · exact MeasurableSet.empty
  · exact (orderedFKCodeOccupied_measurable d a n i.val).inter
      (orderedFKCodeOccupied_measurable d b n (i.val+shift))

theorem orderedFKWindowBadMesh_measurable (d : Γ→Bool) (T : Finset Γ) (D : Finset ℕ) (N : ℕ) :
    MeasurableSet (orderedFKWindowBadMesh d T D N) := by
  have hI : MeasurableSet (orderedFKWindowIntraBad d T N) := by
    unfold orderedFKWindowIntraBad
    apply MeasurableSet.iUnion
    intro a
    unfold orderedFKDyadicPairTail
    exact MeasurableSet.iUnion (fun k=>orderedFKDyadicPairEvent_measurable d a a 1 (N+k))
  have hX : MeasurableSet (orderedFKWindowInterBad d T N) := by
    unfold orderedFKWindowInterBad
    exact MeasurableSet.iUnion (fun p : T×T=>orderedFKDyadicPairEvent_measurable d p.1 p.2 0 N)
  have hQ : MeasurableSet (orderedFKWindowQueryBad d T D N) := by
    unfold orderedFKWindowQueryBad
    exact MeasurableSet.iUnion (fun p : T×D=>orderedFKCodeOccupied_measurable d p.1 N p.2)
  exact hI.union (hX.union hQ)

def orderedFKWindowBadMeshConstant (r : Γ→ℝ≥0) (T : Finset Γ) (k : ℕ) : ℝ≥0∞ :=
  (∑ a : T,((r a:ℝ≥0∞)*r a)*2) +
    ((∑ p : T×T,(r p.1:ℝ≥0∞)*r p.2) + (k:ℝ≥0∞)*(∑ a : T,(r a:ℝ≥0∞)))

theorem orderedFKWindowBadMeshConstant_ne_top (r : Γ→ℝ≥0) (T : Finset Γ) (k : ℕ) :
    orderedFKWindowBadMeshConstant r T k≠⊤ := by
  unfold orderedFKWindowBadMeshConstant
  simp [ENNReal.add_ne_top,ENNReal.mul_ne_top]

theorem orderedFKWindowBadMesh_measure_le (d : Γ→Bool)
    (μ : Measure (OrderedFKDyadicIndex Γ→Bool)) (r : Γ→ℝ≥0)
    (hM : OrderedFKDyadicFirstTwoMoments d μ r)
    (T : Finset Γ) (D : Finset ℕ) (N k : ℕ) (hD : D.card≤k) :
    μ (orderedFKWindowBadMesh d T D N)≤
      orderedFKWindowBadMeshConstant r T k*orderedFKDyadicMassWidth N := by
  let ε := orderedFKDyadicMassWidth N
  have hI : μ (orderedFKWindowIntraBad d T N)≤(∑ a : T,((r a:ℝ≥0∞)*r a)*2)*ε := by
    unfold orderedFKWindowIntraBad
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    have h := orderedFKDyadicPairTail_measure_le d μ r hM a a 1 N
    simpa only [ε,mul_assoc,mul_comm (orderedFKDyadicMassWidth N) 2] using h
  have hX : μ (orderedFKWindowInterBad d T N)≤(∑ p : T×T,(r p.1:ℝ≥0∞)*r p.2)*ε := by
    unfold orderedFKWindowInterBad
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype,Finset.sum_mul]
    exact Finset.sum_le_sum fun p _=>orderedFKDyadicPairEvent_measure_le d μ r hM p.1 p.2 0 N
  have hQ : μ (orderedFKWindowQueryBad d T D N)≤((k:ℝ≥0∞)*(∑ a : T,(r a:ℝ≥0∞)))*ε := by
    unfold orderedFKWindowQueryBad
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    calc
      _ ≤ ∑ p : T×D,(r p.1:ℝ≥0∞)*ε := Finset.sum_le_sum fun p _=>hM.one p.1 N p.2
      _ = ((D.card:ℝ≥0∞)*(∑ a : T,(r a:ℝ≥0∞)))*ε := by
        rw [←Finset.sum_mul,Fintype.sum_prod_type]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,←Finset.mul_sum]
      _ ≤ _ := by gcongr
  unfold orderedFKWindowBadMesh orderedFKWindowBadMeshConstant
  refine (measure_union_le _ _).trans (add_le_add hI ((measure_union_le _ _).trans (add_le_add hX hQ))) |>.trans_eq ?_
  simp only [add_mul,ε]

end TFIMCKG
