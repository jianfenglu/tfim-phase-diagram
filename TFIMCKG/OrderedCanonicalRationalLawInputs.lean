module
public import TFIMCKG.OrderedCanonicalFiniteJumpSupport

/-! Bridge from the ordinary rational candidate to the original analytic
path interface. The candidate law, all rational coordinates, wall, padding
and physical Gibbs exhaustion stay unchanged. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical NNReal NNRat Topology

theorem orderedCanonicalUnitLeftPath_zero (w : OrderedGlobalRationalPath) (x : ℤ×ℤ) :
    orderedCanonicalUnitLeftPath w x 0=w (x,orderedWorldlineZeroRational) := by
  simp [orderedCanonicalUnitLeftPath,orderedWorldlineDecode]

theorem orderedCanonicalRationalLaw_inputs (wall : OrderedBoxWall) (pad : Bool)
    (g : ℝ≥0) (K : ℝ)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad) μ) :
    (∀ x (t : OrderedUnitWorldlineTime),
      Measurable (fun w=>orderedCanonicalUnitLeftPath w x t.val)) ∧
    (∀ᵐ w ∂μ,∀ x,OrderedWorldlineLeftRegular (orderedCanonicalUnitLeftPath w x)) ∧
    orderedPhysicalWorldlineSupport μ orderedCanonicalUnitLeftPath ∧
    OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R wall g K pad)
      (μ.map (fun w=>orderedWorldlineRationalRead (orderedCanonicalUnitLeftPath w))) := by
  have hRead := orderedLimit_canonicalUnitLeftPath_rationalMap wall pad g K μ hConv
  refine ⟨fun x t=>orderedCanonicalUnitLeftPath_measurable x t.val,?_ ,
    orderedLimit_canonicalUnitLeftPath_support wall pad g K μ hConv,?_⟩
  · filter_upwards [orderedLimit_canonicalUnitLeftPath_ae wall pad g K μ hConv] with w hw
    exact fun x=>(hw x).1
  · rw [hRead]
    exact hConv

end TFIMCKG
