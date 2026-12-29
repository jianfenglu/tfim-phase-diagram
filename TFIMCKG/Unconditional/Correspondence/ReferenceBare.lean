module

public import TFIMCKG.Unconditional.Correspondence.RightRods

/-! The one-site reference is the physical readout of the rate-`g` tagged
Poisson bridge on a singleton. The fair initial sign and the even-count
condition are part of the existing bridge measure. -/

@[expose] public noncomputable section
namespace TFIMCKG

open MeasureTheory
open scoped NNReal

theorem rodReference_isProbability (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (g : ℝ≥0) :
    IsProbabilityMeasure (orderedUniformPoissonWorldline V g) :=
  orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g)

/-- An independent single trajectory, with flips through the observation time. -/
def rodBareLaw (g : ℝ≥0) : Measure (OrderedUnitWorldlineTime → Bool) :=
  (orderedUniformPoissonWorldline Unit g).map
    (fun w t => rodRightPath w () t.val)

theorem rodBareRead_measurable :
    Measurable (fun (w : OrderedPoissonWorldlineSample Unit) (t : OrderedUnitWorldlineTime) =>
      rodRightPath w () t.val) :=
  Measurable.of_eval (fun t => (measurable_pi_apply ((),t)).comp rodRightRead_measurable)

instance rodBareLaw_isProbability (g : ℝ≥0) : IsProbabilityMeasure (rodBareLaw g) :=
  (Measure.isProbabilityMeasure_map_iff rodBareRead_measurable.aemeasurable).mpr
    (rodReference_isProbability Unit g)

end TFIMCKG
