module
public import TFIMCKG.OrderedReferenceRationalCylinders
public import Mathlib.MeasureTheory.Constructions.Cylinders

/-! Equality of the actual pushed-forward rational path laws as
measures, not only of single-time marginals. All finite restrictions
are compared with one common mesh, then the cylinder π-system is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Classical NNReal ENNReal

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable [Nonempty A] [Nonempty B] [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSingletonClass A] [MeasurableSingletonClass B] [MeasurableSingletonClass (A⊕B)]

def orderedWorldlineRationalRead {V : Type} (S : V→ℝ→Bool)
    (x : V×OrderedWorldlineRationalTime) : Bool :=
  S x.1 (x.2.1:ℝ)

theorem orderedUniformPoissonRationalProductLaw (g : ℝ≥0) :
    (orderedUniformPoissonWorldline (A⊕B) g).map
      (fun w=>orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)) =
    ((orderedUniformPoissonWorldline A g).prod (orderedUniformPoissonWorldline B g)).map
      (fun w=>orderedWorldlineRationalRead (orderedWorldlineSeparatedPath w)) := by
  let I := (A⊕B)×OrderedWorldlineRationalTime
  let X := I→Bool
  let U := orderedUniformPoissonWorldline (A⊕B) g
  let VA := orderedUniformPoissonWorldline A g
  let VB := orderedUniformPoissonWorldline B g
  let V := VA.prod VB
  let L := fun w : OrderedPoissonWorldlineSample (A⊕B) =>
    orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)
  let R := fun w : OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B =>
    orderedWorldlineRationalRead (orderedWorldlineSeparatedPath w)
  have hL : Measurable L := by
    apply Measurable.of_eval
    intro x
    exact orderedPoissonWorldlinePath_measurable x.1 (x.2.1:ℝ)
  have hR : Measurable R := by
    apply Measurable.of_eval
    rintro ⟨a|b,t⟩
    · exact (orderedPoissonWorldlinePath_measurable a (t.1:ℝ)).comp measurable_fst
    · exact (orderedPoissonWorldlinePath_measurable b (t.1:ℝ)).comp measurable_snd
  let _ : IsProbabilityMeasure U := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum (A⊕B)) g (orderedUniformPoissonRate_tag (A⊕B) g)
  let _ : IsProbabilityMeasure VA := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g)
  let _ : IsProbabilityMeasure VB := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum B) g (orderedUniformPoissonRate_tag B g)
  let _ : IsProbabilityMeasure V := inferInstanceAs (IsProbabilityMeasure (VA.prod VB))
  let _ : IsProbabilityMeasure (U.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (V.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  change U.map L=V.map R
  refine ext_of_generate_finite (measurableCylinders (fun _ : I=>Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (fun T hT=>?_ ) (by simp)
  obtain ⟨s,C,hC,rfl⟩ := (mem_measurableCylinders _).mp hT
  let F : (s→Bool)→ℝ := C.indicator 1
  have hRestr : Measurable (fun x : X => s.restrict x) :=
    Measurable.of_eval (fun i=>measurable_pi_apply i.val)
  have hCyl : MeasurableSet (cylinder s C) := hRestr hC
  have hF : Measurable F := measurable_const.indicator hC
  have hRI : Integrable (fun w=>F (s.restrict (R w))) V := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (hF.comp (hRestr.comp hR)).aestronglyMeasurable
    · apply ae_of_all
      intro w
      by_cases hw : s.restrict (R w)∈C <;> simp [F,hw]
  have h := orderedUniformPoissonReference_rationalCylinder_split g
    (fun i : s=> i.val.1) (fun i : s=> i.val.2) F hRI
  have hIndL : (fun w=>F (s.restrict (L w))) =
      (L ⁻¹' cylinder s C).indicator (1 : OrderedPoissonWorldlineSample (A⊕B)→ℝ) := by
    funext w
    by_cases hw : s.restrict (L w)∈C <;> simp [F,hw,cylinder,Set.indicator]
  have hIndR : (fun w=>F (s.restrict (R w))) =
      (R ⁻¹' cylinder s C).indicator
        (1 : OrderedPoissonWorldlineSample A × OrderedPoissonWorldlineSample B→ℝ) := by
    funext w
    by_cases hw : s.restrict (R w)∈C <;> simp [F,hw,cylinder,Set.indicator]
  change (∫w,F (s.restrict (L w)) ∂U)=(∫w,F (s.restrict (R w)) ∂V) at h
  rw [hIndL,hIndR,integral_indicator_one (hL hCyl),integral_indicator_one (hR hCyl),
    ← map_measureReal_apply hL hCyl,← map_measureReal_apply hR hCyl] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

end TFIMCKG
