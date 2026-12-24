module
public import TFIMCKG.OrderedNativeFromRationalPhaseZeroLaws
public import TFIMCKG.OrderedBGWiredPlusRegistration

/-! Strictly ordered native terminal with the two positive time-zero
means supplied by the exact BG field/wired one-point registration.
The common free/wired FK and all three rational limits remain explicit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal ENNReal Topology Interval

variable {Ξ : Type} [MeasurableSpace Ξ]

theorem tfim_CKG_both_exponential_from_BG_wired_onePoint_and_rationalPhaseZeroLaws
    [∀ r i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    [∀ n h i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (K u v A : ℝ) (g : ℝ≥0) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<(g:ℝ))
    (hStrictU : tfimThermalCriticalCoupling (g:ℝ)<u) (hA : 0<A)
    (B : ℝ→ℕ→ℝ) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ)
    (hFields : OrderedBGFieldRegistration (g:ℝ) M m)
    (hWired : OrderedBGWiredOnePointRegistration g B m)
    (hOrder : (orderedBGPositiveSet m).Nonempty)
    (μu : Measure OrderedGlobalRationalPath) [IsProbabilityMeasure μu]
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
    (hGHS : OrderedFiniteFerromagneticIsingGHS)
    (hConvP : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g v true) μp)
    (hConvM : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin false) g v false) μm)
    (hConvF : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R .free g v false) μf) :
    OrderedGaussianExponentialSlowdown .periodic K (g:ℝ) ∧
      OrderedGaussianExponentialSlowdown .free K (g:ℝ) := by
  let p := tfimThermalMagnetization u (g:ℝ)
  let a := tfimThermalMagnetization v (g:ℝ)
  have hv : 0≤v := hu.trans huv.le
  have hMeanu : (∫ w,spin (w ((0,0),orderedWorldlineZeroRational)) ∂μu)=p :=
    ordered_BG_thermal_plus_origin_eq g hg u hu B M m hFields hWired μu hConvU
  have hmp0 : (∫ w,spin (w ((0,0),orderedWorldlineZeroRational)) ∂μp)=a :=
    ordered_BG_thermal_plus_origin_eq g hg v hv B M m hFields hWired μp hConvP
  have hp : 0<p := by
    rw [←hMeanu]
    exact ordered_BG_thermal_plus_origin_positive g hg u hu B M m
      hFields hWired hOrder hStrictU μu hConvU
  have ha : 0<a := by
    rw [←hmp0]
    exact ordered_BG_thermal_plus_origin_positive g hg v hv B M m
      hFields hWired hOrder (hStrictU.trans huv) μp hConvP
  exact tfim_CKG_both_exponential_from_rationalPhaseZeroLaws K u v p a A g hu huv hvK hg
    hp ha hA μu hMeanu hConvU μFK hFreeFK wired hEqual addresses read hRead μf μp μm
    hFreeColor hPlusColor hMinusColor hmp0 hGHS hConvP hConvM hConvF

end TFIMCKG
