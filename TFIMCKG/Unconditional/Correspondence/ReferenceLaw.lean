module

public import TFIMCKG.Unconditional.Correspondence.ReferenceBare
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! The strict and inclusive Poisson readouts have the same reference
law on the product sigma algebra. Null sets here depend on the finite
set of requested times. This does not identify the readouts pointwise. -/

@[expose] public noncomputable section
namespace TFIMCKG

open MeasureTheory ProbabilityTheory
open scoped NNReal

section Reference

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The unweighted bridge has no mark in any prescribed finite set of times. -/
theorem rodReference_ae_avoids (g : ℝ≥0) (Q : Finset ℝ) :
    ∀ᵐ w ∂orderedUniformPoissonWorldline V g, ∀ i, (w.2.2 i).2 ∉ Q := by
  let r := orderedUniformPoissonRate V g
  let p := orderedUniformPoissonTag V
  let H := orderedPoissonWorldlineCloses (V := V)
  have h := (Measure.quasiMeasurePreserving_snd (μ := orderedFairWorldlineSigns V)
    (ν := markedPoissonCircleLaw r p)).tendsto_ae.eventually
      (markedPoissonCircle_ae_timeSupport r p (orderedUniformPoissonTag_sum V) Q)
  exact (h.filter_mono (cond_absolutelyContinuous (s := H)).ae_le).mono
    (fun _ hw i => (hw i).2)

omit [Nonempty V] in
theorem rodReferenceRead_measurable :
    Measurable (orderedWorldlineRealRead ∘ orderedPoissonWorldlinePath (V := V)) :=
  Measurable.of_eval fun z => orderedPoissonWorldlinePath_measurable z.1 z.2.val

/-- Equality on every real-time cylinder, including at 0 and 1. -/
theorem rodReference_map_rightRead (g : ℝ≥0) :
    (orderedUniformPoissonWorldline V g).map (orderedWorldlineRealRead ∘ rodRightPath) =
    (orderedUniformPoissonWorldline V g).map
      (orderedWorldlineRealRead ∘ orderedPoissonWorldlinePath) := by
  let μ := orderedUniformPoissonWorldline V g
  let _ : IsProbabilityMeasure μ := rodReference_isProbability V g
  let _ : IsProbabilityMeasure (μ.map (orderedWorldlineRealRead ∘ rodRightPath)) :=
    (Measure.isProbabilityMeasure_map_iff rodRightRead_measurable.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (μ.map (orderedWorldlineRealRead ∘ orderedPoissonWorldlinePath)) :=
    (Measure.isProbabilityMeasure_map_iff rodReferenceRead_measurable.aemeasurable).mpr inferInstance
  refine ext_of_generate_finite (measurableCylinders (fun _ : V × OrderedUnitWorldlineTime => Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun D hD => ?_) (by simp)
  have hm := MeasurableSet.of_mem_measurableCylinders hD
  rw [Measure.map_apply rodRightRead_measurable hm,
    Measure.map_apply rodReferenceRead_measurable hm]
  obtain ⟨S,C,_,rfl⟩ := (mem_measurableCylinders _).mp hD
  apply measure_congr
  filter_upwards [rodReference_ae_avoids (V := V) g (S.image fun z => z.2.val)] with w hw
  have he : S.restrict (orderedWorldlineRealRead (rodRightPath w)) =
      S.restrict (orderedWorldlineRealRead (orderedPoissonWorldlinePath w)) := by
    funext i
    exact rodRightPath_eq_of_no_mark w i.val.2.val (fun j hj =>
      hw j (Finset.mem_image.mpr ⟨i.val,i.property,hj.symm⟩)) i.val.1
  exact congrArg (· ∈ C) he

end Reference

/-- The same bare law expressed with the strict prefix convention. -/
theorem rodBareLaw_eq_strict (g : ℝ≥0) :
    rodBareLaw g = (orderedUniformPoissonWorldline Unit g).map
      (fun w (t : OrderedUnitWorldlineTime) => orderedPoissonWorldlinePath w () t.val) := by
  let F : OrderedUnitRodArray Unit → OrderedUnitWorldlineTime → Bool := fun a t => a ((),t)
  have hm : Measurable F := Measurable.of_eval fun t => measurable_pi_apply ((),t)
  have h := congrArg (Measure.map F) (rodReference_map_rightRead (V := Unit) g)
  rw [Measure.map_map hm rodRightRead_measurable,
    Measure.map_map hm rodReferenceRead_measurable] at h
  exact h

end TFIMCKG
