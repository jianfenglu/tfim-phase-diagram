module
public import TFIMCKG.OrderedCanonicalColumnMeanAtZero
public import TFIMCKG.OrderedNativeFromRationalPhaseLaws

/-! Native paired rates may now use the actual rational time-zero plus
magnetization at both intermediate couplings. The time-averaged column
at the second coupling is supplied by the proven one-point equality,
not presumed from a full stationary path law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal ENNReal Topology Interval

variable {Ξ : Type} [MeasurableSpace Ξ]

theorem tfim_CKG_both_exponential_from_rationalPhaseZeroLaws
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
    (hmp0 : (∫ w,spin (w ((0,0),orderedWorldlineZeroRational)) ∂μp)=a)
    (hGHS : OrderedFiniteFerromagneticIsingGHS)
    (hConvP : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g v true) μp)
    (hConvM : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin false) g v false) μm)
    (hConvF : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R .free g v false) μf) :
    OrderedGaussianExponentialSlowdown .periodic K (g:ℝ) ∧
      OrderedGaussianExponentialSlowdown .free K (g:ℝ) := by
  have hmp : (∫ w,orderedSparsePhysicalColumn orderedCanonicalUnitLeftPath 0 w ∂μp)=a :=
    (orderedLimitPinned_sparseColumnMean_eq_zero 0 true true g hg v μp hConvP).trans hmp0
  exact tfim_CKG_both_exponential_from_rationalPhaseLaws K u v p a A g hu huv hvK hg hp ha hA
    μu hMeanu hConvU μFK hFreeFK wired hEqual addresses read hRead μf μp μm
    hFreeColor hPlusColor hMinusColor hmp hGHS hConvP hConvM hConvF

end TFIMCKG
