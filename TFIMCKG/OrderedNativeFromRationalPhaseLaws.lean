module
public import TFIMCKG.OrderedCanonicalRationalLawInputs
public import TFIMCKG.OrderedNativeFromOrdinaryPhaseCovariance

/-! The phase laws may be given directly on the original rational
cylinder carrier. The canonical finite-jump unit representative supplies
the real-time evaluation, left regularity and support for the existing
native terminal, without altering any of the FK painting pushforwards.
The existence of the four ordinary limits and static magnetizations is
still explicit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal ENNReal Topology Interval

variable {Ξ : Type} [MeasurableSpace Ξ]

theorem tfim_CKG_both_exponential_from_rationalPhaseLaws
    [∀ r i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    [∀ n h i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (K u v p a A : ℝ) (g : ℝ≥0) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<(g:ℝ))
    (hp : 0<p) (ha : 0<a) (hA : 0<A)
    (μu : Measure OrderedGlobalRationalPath) [IsProbabilityMeasure μu]
    (hMeanu : (∫ w,spin (w ((0,0),orderedWorldlineZeroRational)) ∂μu)=p)
    (hConvU : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g u true) μu)
    (μFK : Measure Ξ) [IsProbabilityMeasure μFK]
    (hFreeFK : OrderedInfiniteFreeAxialFK v (g:ℝ) (hu.trans huv.le) hg μFK A)
    (wired : Measure Ξ) (hEqual : μFK=wired)
    (addresses : OrderedInfiniteFKColorAddresses μFK hFreeFK.inside)
    (read : (OrderedContinuumFKPoint→Bool)→OrderedGlobalRationalPath) (hRead : Measurable read)
    (μf μp μm : Measure OrderedGlobalRationalPath) [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (hFreeColor : μf=Measure.map (read∘orderedInfiniteFKPaint hFreeFK.inside addresses.address)
      ((μFK.prod orderedFKFairColorTape).prod orderedFKFairBitLaw))
    (hPlusColor : μp=Measure.map
      (fun y=>read (orderedInfiniteFKPaint hFreeFK.inside addresses.address (y,true)))
      (wired.prod orderedFKFairColorTape))
    (hMinusColor : μm=Measure.map
      (fun y=>read (orderedInfiniteFKPaint hFreeFK.inside addresses.address (y,false)))
      (wired.prod orderedFKFairColorTape))
    (hmp : (∫ w,orderedSparsePhysicalColumn orderedCanonicalUnitLeftPath 0 w ∂μp)=a)
    (hGHS : OrderedFiniteFerromagneticIsingGHS)
    (hConvP : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g v true) μp)
    (hConvM : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin false) g v false) μm)
    (hConvF : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R .free g v false) μf) :
    OrderedGaussianExponentialSlowdown .periodic K (g:ℝ) ∧
      OrderedGaussianExponentialSlowdown .free K (g:ℝ) := by
  let _ : IsProbabilityMeasure μf := by
    rw [hFreeColor]
    exact (Measure.isProbabilityMeasure_map_iff
      (hRead.comp (orderedInfiniteFKPaint_measurable addresses)).aemeasurable).mpr inferInstance
  have hMeanu' : (∫ w,orderedPhysicalSpatialSpin orderedCanonicalUnitLeftPath (0,0) w ∂μu)=p := by
    simpa only [orderedPhysicalSpatialSpin,orderedCanonicalUnitLeftPath_zero] using hMeanu
  obtain ⟨hEval,hLeftU,hJumpU,hConvU'⟩ :=
    orderedCanonicalRationalLaw_inputs (.pin true) true g u μu hConvU
  obtain ⟨_,hLeftP,hJumpP,hConvP'⟩ :=
    orderedCanonicalRationalLaw_inputs (.pin true) true g v μp hConvP
  obtain ⟨_,hLeftM,hJumpM,hConvM'⟩ :=
    orderedCanonicalRationalLaw_inputs (.pin false) false g v μm hConvM
  have hConvF' := (orderedCanonicalRationalLaw_inputs .free false g v μf hConvF).2.2.2
  exact tfim_CKG_both_exponential_from_ordinaryMultitimeCovariance K u v p a A g hu huv hvK hg hp ha hA
    μu orderedCanonicalUnitLeftPath hMeanu' hEval hLeftU hJumpU hConvU'
    μFK hFreeFK wired hEqual addresses read hRead μf μp μm hFreeColor hPlusColor hMinusColor
    orderedCanonicalUnitLeftPath hmp hGHS hEval hLeftP hLeftM hJumpP hJumpM hConvP' hConvM' hConvF'

end TFIMCKG
