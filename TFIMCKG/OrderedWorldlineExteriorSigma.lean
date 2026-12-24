module
public import TFIMCKG.OrderedWorldlineLeftRational
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable

/-! Real and rational exterior cylinders generate the same sigma
algebra on left-regular realizations and the same algebra modulo null
sets when only almost-sure left regularity is supplied. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal

variable {Ω : Type*} {I : Type} [m₀ : MeasurableSpace Ω]

abbrev OrderedUnitRodArray (I : Type) := (I×OrderedUnitWorldlineTime)→Bool

def orderedWorldlineRealRead (P : I→ℝ→Bool) : OrderedUnitRodArray I :=
  fun z=>P z.1 z.2.val

def orderedWorldlineRationalFromReal (X : OrderedUnitRodArray I) :
    OrderedRationalRodArray I := fun z=>
  X (z.1,⟨(z.2.val:ℝ),by
    constructor
    · exact_mod_cast (show (0:ℚ≥0)≤z.2.val from zero_le)
    · exact_mod_cast z.2.property.le⟩)

def orderedWorldlineRealFromRational (X : OrderedRationalRodArray I) :
    OrderedUnitRodArray I := fun z=>orderedWorldlineDecode X z.1 z.2

theorem orderedWorldlineRationalFromReal_measurable :
    Measurable (orderedWorldlineRationalFromReal (I:=I)) :=
  Measurable.of_eval (fun _=>measurable_pi_apply _)

theorem orderedWorldlineRealFromRational_measurable :
    Measurable (orderedWorldlineRealFromRational (I:=I)) :=
  Measurable.of_eval (fun z=>orderedWorldlineDecode_measurable z.1 z.2)

def orderedWorldlineRealSigma (P : Ω→I→ℝ→Bool) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun w=>orderedWorldlineRealRead (P w)) inferInstance

def orderedWorldlineRationalSigma (P : Ω→I→ℝ→Bool) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun w=>orderedWorldlineRationalRead (P w)) inferInstance

theorem orderedWorldlineRationalSigma_le_real (P : Ω→I→ℝ→Bool) :
    orderedWorldlineRationalSigma P≤orderedWorldlineRealSigma P := by
  rintro A ⟨B,hB,rfl⟩
  exact ⟨orderedWorldlineRationalFromReal ⁻¹' B,
    orderedWorldlineRationalFromReal_measurable hB,rfl⟩

theorem orderedWorldlineRealSigma_le_eventually_rational (μ : Measure Ω)
    (P : Ω→I→ℝ→Bool) (hP : ∀ᵐ w ∂μ,∀ x,OrderedWorldlineLeftRegular (P w x)) :
    orderedWorldlineRealSigma P≤eventuallyMeasurableSpace (orderedWorldlineRationalSigma P) (ae μ) := by
  rintro A ⟨B,hB,rfl⟩
  refine ⟨(fun w=>orderedWorldlineRationalRead (P w)) ⁻¹' (orderedWorldlineRealFromRational ⁻¹' B),
    ⟨_,orderedWorldlineRealFromRational_measurable hB,rfl⟩,?_⟩
  have hEq : (fun w=>orderedWorldlineRealRead (P w)) =ᵐ[μ]
      (fun w=>orderedWorldlineRealFromRational (orderedWorldlineRationalRead (P w))) := by
    filter_upwards [hP] with w hw
    funext z
    exact (orderedWorldlineDecode_read (P w) z.1 (hw z.1) z.2).symm
  exact hEq.preimage B

theorem orderedWorldlineRealSigma_eq_rational (P : Ω→I→ℝ→Bool)
    (hP : ∀ w x,OrderedWorldlineLeftRegular (P w x)) :
    orderedWorldlineRealSigma P=orderedWorldlineRationalSigma P := by
  apply le_antisymm _ (orderedWorldlineRationalSigma_le_real P)
  rintro A ⟨B,hB,rfl⟩
  refine ⟨orderedWorldlineRealFromRational ⁻¹' B,orderedWorldlineRealFromRational_measurable hB,?_⟩
  ext w
  have hw : orderedWorldlineRealFromRational (orderedWorldlineRationalRead (P w)) =
      orderedWorldlineRealRead (P w) := by
    funext z
    exact orderedWorldlineDecode_read (P w) z.1 (hP w z.1) z.2
  change orderedWorldlineRealFromRational (orderedWorldlineRationalRead (P w))∈B ↔ _
  rw [hw]
  rfl


theorem orderedWorldlineExteriorSigma_eq_mod_null (μ : Measure Ω)
    (P : Ω→I→ℝ→Bool) (hP : ∀ᵐ w ∂μ,∀ x,OrderedWorldlineLeftRegular (P w x)) :
    eventuallyMeasurableSpace (orderedWorldlineRealSigma P) (ae μ) =
      eventuallyMeasurableSpace (orderedWorldlineRationalSigma P) (ae μ) := by
  apply le_antisymm
  · rintro A ⟨B,hB,hAB⟩
    have h := orderedWorldlineRealSigma_le_eventually_rational μ P hP B hB
    obtain ⟨C,hC,hBC⟩ := h
    exact ⟨C,hC,hAB.trans hBC⟩
  · rintro A ⟨B,hB,hAB⟩
    exact ⟨B,orderedWorldlineRationalSigma_le_real P B hB,hAB⟩

end TFIMCKG
