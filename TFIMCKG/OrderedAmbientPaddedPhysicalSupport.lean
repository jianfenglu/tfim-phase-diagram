module
public import TFIMCKG.OrderedRodDefectObservableBounds

/-! The canonical finite Gibbs measure is a probability; its rational
padding is exactly restriction of the actual padded real paths. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal ENNReal

theorem orderedNormalizedGibbsWeight_isProbability_of_bounded {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Ω→ℝ) (hE : Measurable E)
    (C : ℝ) (hB : ∀ w,|E w|≤C) :
    IsProbabilityMeasure (orderedNormalizedGibbsWeight μ E) := by
  let W := Real.exp∘E
  let z := ∫w,W w ∂μ
  have hW : Measurable W := Real.measurable_exp.comp hE
  have hWi : Integrable W μ :=
    (integrable_const (Real.exp C)).mono' hW.aestronglyMeasurable (ae_of_all _ (fun w=>by
      change ‖Real.exp (E w)‖≤Real.exp C
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (hB w)).2))
  have hz : 0<z := (Real.exp_pos (-C)).trans_le (by
    unfold z
    simpa using integral_mono (integrable_const (Real.exp (-C))) hWi
      (fun w=>Real.exp_le_exp.mpr (abs_le.mp (hB w)).1))
  constructor
  change μ.withDensity (fun w=>ENNReal.ofReal (W w/z)) Set.univ=1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (hWi.div_const z)
      (ae_of_all _ (fun w=>div_nonneg (Real.exp_pos _).le hz.le)),
    integral_div,show (∫w,W w ∂μ)=z from rfl,div_self hz.ne',ENNReal.ofReal_one]

theorem orderedAmbientMarkedGibbs_isProbability (R : ℕ) (wall : OrderedBoxWall)
    (g : ℝ≥0) (K : ℝ) : IsProbabilityMeasure (orderedAmbientMarkedGibbs R wall g K) := by
  let A := Site (2*R+1)
  let ν := orderedUniformPoissonWorldline A g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g)
  let s := orderedRectBondSrc (n:=2*R) (h:=2*R)
  let d := orderedRectBondDst (n:=2*R) (h:=2*R)
  let c := orderedAmbientBoxWallAnchor R wall
  let b := orderedBoxWallFixedPath R wall
  let E (a : OrderedPoissonWorldlineSample A) :=
    orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath a) b
  change IsProbabilityMeasure (orderedNormalizedGibbsWeight ν E)
  have hE : Measurable E := (Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d c K b
    (orderedBoxWallFixedPath_finiteJump R wall))).measEnergy
  exact orderedNormalizedGibbsWeight_isProbability_of_bounded ν E hE _
    (fun w=>orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath w) b)

def orderedAmbientPhysicalPadded (R : ℕ) (pad : Bool)
    (w : OrderedPoissonWorldlineSample (Site (2*R+1))) (z : ℤ×ℤ) (t : ℝ) : Bool :=
  if hx : ∃ x,orderedCenteredPhysicalSite R x=z then orderedPoissonWorldlinePath w hx.choose t else pad

theorem orderedAmbientPhysicalPadded_read (R : ℕ) (pad : Bool)
    (w : OrderedPoissonWorldlineSample (Site (2*R+1))) :
    orderedWorldlineRationalRead (orderedAmbientPhysicalPadded R pad w) =
      orderedAmbientRationalReadout R pad w := by
  funext z
  unfold orderedAmbientPhysicalPadded orderedAmbientRationalReadout orderedWorldlineRationalRead orderedAmbientRationalPad
  rfl

theorem orderedAmbientPhysicalPadded_finiteJump (R : ℕ) (pad : Bool)
    (w : OrderedPoissonWorldlineSample (Site (2*R+1))) (z : ℤ×ℤ) :
    OrderedFiniteJump (fun t=>spin (orderedAmbientPhysicalPadded R pad w z t)) := by
  unfold orderedAmbientPhysicalPadded
  split_ifs with h
  · exact orderedPoissonWorldline_spin_finiteJump w h.choose
  · exact orderedFiniteJump_const _

end TFIMCKG
