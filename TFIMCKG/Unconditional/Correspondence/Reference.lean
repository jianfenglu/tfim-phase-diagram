module

public import TFIMCKG.Unconditional.Correspondence.ReferenceSplit

/-! The trajectory reference and Gibbs tilt in the product coordinates
of the paper (current manuscript, lines 1381–1390). -/

@[expose] public noncomputable section
namespace TFIMCKG

open MeasureTheory
open scoped NNReal

/-- On a single site the intensity is `g` and the only tag has mass one.
The bridge conditions the fair sign and marked process on even parity. -/
theorem rodBareLaw_eq_poissonBridge (g : ℝ≥0) :
    rodBareLaw g = (orderedPoissonWorldlineBridge g (fun _ : Unit => 1)).map
      (fun w (t : OrderedUnitWorldlineTime) => rodRightPath w () t.val) := by
  have ht : orderedUniformPoissonTag Unit = fun _ => 1 := by
    funext x
    simp [orderedUniformPoissonTag]
  simp [rodBareLaw, orderedUniformPoissonWorldline, orderedUniformPoissonRate, ht]

/-- The unweighted right readout on the original array is the joint
law of independent copies of the same one-site trajectory. -/
theorem rodReference_eq_pi (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (g : ℝ≥0) :
    (orderedUniformPoissonWorldline V g).map (orderedWorldlineRealRead ∘ rodRightPath) =
      (Measure.pi (fun _ : V => rodBareLaw g)).map
        (MeasurableEquiv.curry V OrderedUnitWorldlineTime Bool).symm :=
  (MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq _).mp (rodReference_map_curry V g)

variable {L : ℕ} (b : Boundary) (K : ℝ) (g : ℝ≥0)

/-- The actual law used by the heat bath, as the normalized spatial tilt
of the product of one-site bridges in the original coordinates. -/
theorem rodMeasure_eq_productGibbsWeight (hL : 0 < L) :
    rodMeasure L b K g = orderedNormalizedGibbsWeight
      ((Measure.pi (fun _ : Site L => rodBareLaw g)).map
        (MeasurableEquiv.curry (Site L) OrderedUnitWorldlineTime Bool).symm)
      (orderedRationalWorldlineEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
        (Empty.elim : Empty → Site L) K Empty.elim ∘ orderedWorldlineRationalFromReal) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  rw [rodMeasure_eq_rightGibbsWeight b K g hL, rodReference_eq_pi]

/-- In site coordinates, the reference is the literal product measure
and the density uses the same measurable version of the spatial action. -/
theorem rodMeasure_map_curry_eq_productGibbsWeight (hL : 0 < L) :
    (rodMeasure L b K g).map (MeasurableEquiv.curry (Site L) OrderedUnitWorldlineTime Bool) =
      orderedNormalizedGibbsWeight (Measure.pi (fun _ : Site L => rodBareLaw g))
        ((orderedRationalWorldlineEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
          (Empty.elim : Empty → Site L) K Empty.elim ∘ orderedWorldlineRationalFromReal) ∘
            (MeasurableEquiv.curry (Site L) OrderedUnitWorldlineTime Bool).symm) := by
  let e := MeasurableEquiv.curry (Site L) OrderedUnitWorldlineTime Bool
  have hm := (orderedRationalWorldlineEnergy_measurable
    (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
    (Empty.elim : Empty → Site L) K Empty.elim).comp
      orderedWorldlineRationalFromReal_measurable
  rw [e.map_apply_eq_iff_map_symm_apply_eq, orderedNormalizedGibbsWeight_map _ _ e.symm.measurable _ hm]
  exact rodMeasure_eq_productGibbsWeight b K g hL

end TFIMCKG
