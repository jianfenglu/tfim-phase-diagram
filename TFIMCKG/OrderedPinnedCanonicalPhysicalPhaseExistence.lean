module
public import TFIMCKG.OrderedPinnedRationalPhaseExistence
public import TFIMCKG.OrderedCanonicalRationalLawInputs

/-! The pinned candidate laws are honest ordinary local limits.
The same rational laws then carry the verified canonical physical
left paths; event support and exact rational readout are not inputs.
This does not register any infinite FK phase or the free limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal Topology

def OrderedCanonicalOrdinaryPinnedPhase (b : Bool) (g : ℝ≥0) (K : ℝ)
    (μ : Measure OrderedGlobalRationalPath) : Prop :=
    (∀ x (t : OrderedUnitWorldlineTime),
      Measurable (fun w=>orderedCanonicalUnitLeftPath w x t.val)) ∧
    (∀ᵐ w ∂μ,∀ x,OrderedWorldlineLeftRegular (orderedCanonicalUnitLeftPath w x)) ∧
    orderedPhysicalWorldlineSupport μ orderedCanonicalUnitLeftPath ∧
    OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R (.pin b) g K b)
      (μ.map (fun w=>orderedWorldlineRationalRead (orderedCanonicalUnitLeftPath w)))

theorem orderedAmbientPinned_signed_canonicalPhysicalPhases_exist
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K) :
    ∃ μp μm : ProbabilityMeasure OrderedGlobalRationalPath,
      OrderedCanonicalOrdinaryPinnedPhase true g K μp ∧
      OrderedCanonicalOrdinaryPinnedPhase false g K μm ∧
      (μp : Measure OrderedGlobalRationalPath).map orderedRationalGlobalSpinFlip=μm := by
  obtain ⟨μp,μm,hp,hm,hf⟩ := orderedAmbientPinned_signed_rationalPhases_exist g hg K hK
  exact ⟨μp,μm,orderedCanonicalRationalLaw_inputs (.pin true) true g K μp hp,
    orderedCanonicalRationalLaw_inputs (.pin false) false g K μm hm,hf⟩

end TFIMCKG
