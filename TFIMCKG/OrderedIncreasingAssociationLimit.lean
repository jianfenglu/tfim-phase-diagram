module
public import TFIMCKG.OrderedIncreasingEventClosure

/-! Positive association survives the sequential monotone closure in
each variable. The upper-limit step is legitimate because all
carrier laws are finite and each approximating event is measurable. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology ENNReal

variable {I : Type}

def OrderedEventAssociation (μ : Measure (I→Bool)) (A B : Set (I→Bool)) : Prop :=
  μ.real A*μ.real B≤μ.real (A∩B)

theorem orderedEventAssociation_symm (μ : Measure (I→Bool)) {A B : Set (I→Bool)}
    (h : OrderedEventAssociation μ A B) : OrderedEventAssociation μ B A := by
  simpa only [OrderedEventAssociation,mul_comm,Set.inter_comm] using h

private theorem orderedMeasureReal_iUnion_tendsto (μ : Measure (I→Bool)) [IsFiniteMeasure μ]
    (A : ℕ→Set (I→Bool)) (hA : Monotone A) :
    Tendsto (fun n=>μ.real (A n)) atTop (𝓝 (μ.real (⋃ n,A n))) := by
  apply (ENNReal.tendsto_toReal_iff (fun _=>measure_ne_top _ _) (measure_ne_top _ _)).mpr
  exact tendsto_measure_iUnion_atTop (μ:=μ) hA

private theorem orderedMeasureReal_iInter_tendsto (μ : Measure (I→Bool)) [IsFiniteMeasure μ]
    (A : ℕ→Set (I→Bool)) (hA : Antitone A) (hm : ∀ n,MeasurableSet (A n)) :
    Tendsto (fun n=>μ.real (A n)) atTop (𝓝 (μ.real (⋂ n,A n))) := by
  apply (ENNReal.tendsto_toReal_iff (fun _=>measure_ne_top _ _) (measure_ne_top _ _)).mpr
  exact tendsto_measure_iInter_atTop (μ:=μ) (fun n=>(hm n).nullMeasurableSet) hA
    ⟨0,measure_ne_top _ _⟩

theorem orderedEventAssociation_iUnion_right (μ : Measure (I→Bool)) [IsFiniteMeasure μ]
    (A : Set (I→Bool)) (B : ℕ→Set (I→Bool)) (hB : Monotone B)
    (h : ∀ n,OrderedEventAssociation μ A (B n)) :
    OrderedEventAssociation μ A (⋃ n,B n) := by
  unfold OrderedEventAssociation
  rw [Set.inter_iUnion]
  apply le_of_tendsto_of_tendsto' ((orderedMeasureReal_iUnion_tendsto μ B hB).const_mul _)
  · exact orderedMeasureReal_iUnion_tendsto μ _ (fun i j hij=>Set.inter_subset_inter_right _ (hB hij))
  · exact h

theorem orderedEventAssociation_iInter_right (μ : Measure (I→Bool)) [IsFiniteMeasure μ]
    (A : Set (I→Bool)) (hA : MeasurableSet A) (B : ℕ→Set (I→Bool))
    (hB : Antitone B) (hm : ∀ n,MeasurableSet (B n))
    (h : ∀ n,OrderedEventAssociation μ A (B n)) :
    OrderedEventAssociation μ A (⋂ n,B n) := by
  unfold OrderedEventAssociation
  rw [Set.inter_iInter]
  apply le_of_tendsto_of_tendsto' ((orderedMeasureReal_iInter_tendsto μ B hB hm).const_mul _)
  · exact orderedMeasureReal_iInter_tendsto μ _ (fun i j hij=>Set.inter_subset_inter_right _ (hB hij))
      (fun n=>hA.inter (hm n))
  · exact h

theorem orderedEventAssociation_of_increasingCylinders (μ : Measure (I→Bool)) [IsFiniteMeasure μ]
    (h : ∀ A B,OrderedIncreasingCylinder A → OrderedIncreasingCylinder B → OrderedEventAssociation μ A B)
    {A B : Set (I→Bool)} (hA : OrderedIncreasingEvent A) (hB : OrderedIncreasingEvent B) :
    OrderedEventAssociation μ A B := by
  have hRight : ∀ {C},OrderedIncreasingCylinder C → OrderedEventAssociation μ C B := by
    intro C hC
    have hm := orderedIncreasingEvent_measurable (OrderedIncreasingEvent.atom hC)
    induction hB with
    | atom hB => exact h C _ hC hB
    | fromBelow ht _ ih => exact orderedEventAssociation_iUnion_right μ C _ ht ih
    | fromAbove ht Hb ih =>
      exact orderedEventAssociation_iInter_right μ C hm _ ht
        (fun n=>orderedIncreasingEvent_measurable (Hb n)) ih
  have hm := orderedIncreasingEvent_measurable hB
  induction hA with
  | atom ha => exact hRight ha
  | fromBelow ht _ ih =>
    exact orderedEventAssociation_symm μ
      (orderedEventAssociation_iUnion_right μ B _ ht (fun n=>orderedEventAssociation_symm μ (ih n)))
  | fromAbove ht Ha ih =>
    exact orderedEventAssociation_symm μ
      (orderedEventAssociation_iInter_right μ B hm _ ht (fun n=>orderedIncreasingEvent_measurable (Ha n))
        (fun n=>orderedEventAssociation_symm μ (ih n)))

end TFIMCKG
