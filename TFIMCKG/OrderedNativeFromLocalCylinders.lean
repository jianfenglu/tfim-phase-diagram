module
public import TFIMCKG.OrderedNativeFromSignedWorldlineDLR
public import TFIMCKG.OrderedCenteredSparseLocalLimits
public import TFIMCKG.OrderedHardRectSpinLocalLimits

/-! Paired native slowdown with the three signed specifications
supplied by actual local-cylinder limits on physical Poisson layouts.
All remaining thermodynamic data are named as such. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal Topology Interval

variable {Ω Ξ Ωu : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Ωu]

theorem tfim_CKG_both_exponential_from_localCylinderLimits
    [∀ r i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    [∀ n h i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))]
    (K u v p a A : ℝ) (g : ℝ≥0) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<(g:ℝ))
    (hp : 0<p) (ha : 0<a) (hA : 0<A)
    (μu : Measure Ωu) [IsProbabilityMeasure μu]
    (pathsU : Ωu→(ℤ×ℤ)→ℝ→Bool)
    (hσu : ∀ x,Integrable (orderedPhysicalSpatialSpin pathsU x) μu)
    (hMeanu : (∫ω,orderedPhysicalSpatialSpin pathsU (0,0) ω ∂μu)=p)
    (hTranslateu : ∀ x,(∫ω,orderedPhysicalSpatialSpin pathsU x ω ∂μu)=
      (∫ω,orderedPhysicalSpatialSpin pathsU (0,0) ω ∂μu))
    (hEvalU : ∀ x (s : OrderedUnitWorldlineTime), Measurable (fun w=>pathsU w x s.val))
    (hLeftU : ∀ᵐ w ∂μu,∀ x,OrderedWorldlineLeftRegular (pathsU w x))
    (hJumpU : orderedPhysicalWorldlineSupport μu pathsU)
    (hConvU : ∀ n h,OrderedHardRectSpinCylinderConvergence n h g u
      (μu.map (fun w=>orderedWorldlineRationalRead (pathsU w))))
    (μFK : Measure Ξ) [IsProbabilityMeasure μFK]
    (hFreeFK : OrderedInfiniteFreeAxialFK v (g:ℝ) (hu.trans huv.le) hg μFK A)
    (wired : Measure Ξ) (hEqual : μFK=wired)
    (addresses : OrderedInfiniteFKColorAddresses μFK hFreeFK.inside)
    (read : (OrderedContinuumFKPoint→Bool)→Ω) (hRead : Measurable read)
    (μf μp μm : Measure Ω) [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (hFreeColor : μf=Measure.map (read∘orderedInfiniteFKPaint hFreeFK.inside addresses.address)
      ((μFK.prod orderedFKFairColorTape).prod orderedFKFairBitLaw))
    (hPlusColor : μp=Measure.map
      (fun y=>read (orderedInfiniteFKPaint hFreeFK.inside addresses.address (y,true)))
      (wired.prod orderedFKFairColorTape))
    (hMinusColor : μm=Measure.map
      (fun y=>read (orderedInfiniteFKPaint hFreeFK.inside addresses.address (y,false)))
      (wired.prod orderedFKFairColorTape))
    (paths : Ω→(ℤ×ℤ)→ℝ→Bool) (X : Ω→ℝ)
    (hz : ∀ j,Measurable (orderedSparsePhysicalColumn paths j))
    (hzb : ∀ j ω, |orderedSparsePhysicalColumn paths j ω|≤1)
    (hX : Measurable X) (hXb : ∀ ω, |X ω|≤1)
    (hmp : (∫ω,orderedSparsePhysicalColumn paths 0 ω ∂μp)=a)
    (hmm : (∫ω,orderedSparsePhysicalColumn paths 0 ω ∂μm)=-a)
    (hGHS : OrderedSparseMeshGHS v (g:ℝ))
    (hEval : ∀ x (s : OrderedUnitWorldlineTime), Measurable (fun w=>paths w x s.val))
    (hLeftP : ∀ᵐ w ∂μp,∀ x,OrderedWorldlineLeftRegular (paths w x))
    (hLeftM : ∀ᵐ w ∂μm,∀ x,OrderedWorldlineLeftRegular (paths w x))
    (hJumpP : orderedPhysicalWorldlineSupport μp paths)
    (hJumpM : orderedPhysicalWorldlineSupport μm paths)
    (hRemote : ∀ r,∀ᶠ j in atTop,
      @Measurable Ω ℝ (orderedCenteredRealOutside r paths) _ (orderedSparsePhysicalColumn paths j))
    (hStatP : ∀ j,Measure.map (orderedSparsePhysicalColumn paths j) μp =
      Measure.map (orderedSparsePhysicalColumn paths 0) μp)
    (hStatM : ∀ j,Measure.map (orderedSparsePhysicalColumn paths j) μm =
      Measure.map (orderedSparsePhysicalColumn paths 0) μm)
    (hConvP : ∀ t∈Set.Ioc 0 v,∀ k (pos : Fin k→ℕ),∀ᶠ r in atTop,Nonempty
      (OrderedCenteredSparseCylinderConvergence r true g v t k pos
        (μp.map (fun w=>orderedWorldlineRationalRead (paths w)))))
    (hConvM : ∀ t∈Set.Ioc 0 v,∀ k (pos : Fin k→ℕ),∀ᶠ r in atTop,Nonempty
      (OrderedCenteredSparseCylinderConvergence r false g v t k pos
        (μm.map (fun w=>orderedWorldlineRationalRead (paths w)))))
    (hPureP : ∀ t∈Set.Ioc 0 v,∀ k (P : Fin k→ℕ),
      Tendsto (orderedSparseSignedBoxMoment v g t k P true) atTop
        (𝓝 (∫w,orderedSparseColumnTilt (orderedSparsePhysicalColumn paths) t k P w ∂μp)))
    (hPureM : ∀ t∈Set.Ioc 0 v,∀ k (P : Fin k→ℕ),
      Tendsto (orderedSparseSignedBoxMoment v g t k P false) atTop
        (𝓝 (∫w,orderedSparseColumnTilt (orderedSparsePhysicalColumn paths) t k P w ∂μm)))
    (hLocal : OrderedSparseActualLocalPhaseLimits μf μp (orderedSparsePhysicalColumn paths) X v (g:ℝ)) :
    OrderedGaussianExponentialSlowdown .periodic K (g:ℝ) ∧
      OrderedGaussianExponentialSlowdown .free K (g:ℝ) := by
  let specU := orderedRectActualSignedDLRSpec_of_localLimits g u μu pathsU
    hEvalU hLeftU hJumpU hConvU
  let specP := orderedSparseActualSignedDLRSpec_of_localLimits true g v μp paths
    hEval hLeftP hJumpP hRemote hStatP hConvP
  let specM := orderedSparseActualSignedDLRSpec_of_localLimits false g v μm paths
    hEval hLeftM hJumpM hRemote hStatM hConvM
  exact tfim_CKG_both_exponential_from_signed_worldline_DLR K u v p a A g hu huv hvK hg hp ha hA
    μu pathsU hσu hMeanu hTranslateu specU μFK hFreeFK wired hEqual addresses read hRead
    μf μp μm hFreeColor hPlusColor hMinusColor paths X hz hzb hX hXb hmp hmm hGHS
    specP specM hPureP hPureM hLocal

end TFIMCKG
