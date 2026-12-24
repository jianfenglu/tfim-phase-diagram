module
public import TFIMCKG.OrderedCylinderLimitCovariance

/-! Cylinder limits are actual probability laws. Upper cylinder moments
are sufficient to compare two such laws under domain squeeze. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical ENNReal NNReal Topology Interval

variable {I : Type}

def orderedPositiveRationalCylinder (S : Finset I) : Set (I→Bool) :=
  {X | ∀ i∈S,X i=true}

theorem orderedPositiveRationalCylinder_measurable (S : Finset I) :
    MeasurableSet (orderedPositiveRationalCylinder S) := by
  have h : orderedPositiveRationalCylinder S = ⋂ i : S,{X | X i.val=true} := by
    ext X
    simp [orderedPositiveRationalCylinder]
  rw [h]
  apply MeasurableSet.iInter
  intro i
  change MeasurableSet ((fun X : I→Bool => X i.val) ⁻¹' ({true} : Set Bool))
  exact (measurable_pi_apply i.val) (measurableSet_singleton true)

theorem orderedPositiveRationalCylinder_finite (S : Finset I) :
    OrderedFiniteRationalObservable ((orderedPositiveRationalCylinder S).indicator (1 : (I→Bool)→ℝ)) := by
  refine ⟨S,fun a=>if ∀ i,a i=true then 1 else 0,?_⟩
  funext X
  have h : (∀ i : S,S.restrict X i=true) ↔ X∈orderedPositiveRationalCylinder S := by
    constructor
    · intro h i hi
      exact h ⟨i,hi⟩
    · intro h i
      exact h i.val i.property
  rw [Set.indicator_apply,←h]
  simp only [Pi.one_apply]

theorem orderedPositiveRationalCylinders_generate :
    MeasurableSpace.generateFrom (Set.range (orderedPositiveRationalCylinder (I:=I))) =
      (inferInstance : MeasurableSpace (I→Bool)) := by
  let m := MeasurableSpace.generateFrom (Set.range (orderedPositiveRationalCylinder (I:=I)))
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨S,rfl⟩
    exact orderedPositiveRationalCylinder_measurable S
  · have hid : @Measurable (I→Bool) (I→Bool) m MeasurableSpace.pi id := by
      apply Measurable.of_eval
      intro i
      apply measurable_to_countable'
      intro b
      have hp : @MeasurableSet _ m (orderedPositiveRationalCylinder ({i} : Finset I)) :=
        MeasurableSpace.measurableSet_generateFrom ⟨{i},rfl⟩
      cases b
      · convert hp.compl using 1
        ext X
        cases X i <;> simp [orderedPositiveRationalCylinder]
      · convert hp using 1
        ext X
        simp [orderedPositiveRationalCylinder]
    intro D hD
    exact hid hD

theorem orderedPositiveRationalCylinders_ext
    (μ ν : Measure (I→Bool)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ S : Finset I, μ.real (orderedPositiveRationalCylinder S) =
      ν.real (orderedPositiveRationalCylinder S)) : μ=ν := by
  refine ext_of_generate_finite (Set.range orderedPositiveRationalCylinder)
    orderedPositiveRationalCylinders_generate.symm ?_ (fun D hD=>?_) (by simp)
  · rintro _ ⟨S,rfl⟩ _ ⟨T,rfl⟩ _
    refine ⟨S∪T,?_⟩
    ext X
    simp [orderedPositiveRationalCylinder,Finset.mem_union,or_imp,forall_and]
  · obtain ⟨S,rfl⟩ := hD
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp (h S)

end TFIMCKG
