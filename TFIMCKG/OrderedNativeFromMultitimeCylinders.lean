module
public import TFIMCKG.OrderedNativeFromLocalCylinders
public import TFIMCKG.OrderedCenteredSparseFromMultitime
public import TFIMCKG.OrderedHardRectSpinFromMultitime

/-! Paired ordered CKG endpoint under ordinary multitime convergence
of actual canonical boxes at the three proposed phases. The two
weighted local-limit families are derived, not theorem hypotheses. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal Topology Interval

variable {Ω Ξ Ωu : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Ωu]

theorem tfim_CKG_both_exponential_from_multitimeCylinderLimits
    [∀ r i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    [∀ n h i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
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
    (hConvU : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g u true)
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
    (hConvP : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g v true)
      (μp.map (fun w=>orderedWorldlineRationalRead (paths w))))
    (hConvM : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin false) g v false)
      (μm.map (fun w=>orderedWorldlineRationalRead (paths w))))
    (hPureP : ∀ t∈Set.Ioc 0 v,∀ k (P : Fin k→ℕ),
      Tendsto (orderedSparseSignedBoxMoment v g t k P true) atTop
        (𝓝 (∫w,orderedSparseColumnTilt (orderedSparsePhysicalColumn paths) t k P w ∂μp)))
    (hPureM : ∀ t∈Set.Ioc 0 v,∀ k (P : Fin k→ℕ),
      Tendsto (orderedSparseSignedBoxMoment v g t k P false) atTop
        (𝓝 (∫w,orderedSparseColumnTilt (orderedSparsePhysicalColumn paths) t k P w ∂μm)))
    (hLocal : OrderedSparseActualLocalPhaseLimits μf μp (orderedSparsePhysicalColumn paths) X v (g:ℝ)) :
    OrderedGaussianExponentialSlowdown .periodic K (g:ℝ) ∧
      OrderedGaussianExponentialSlowdown .free K (g:ℝ) := by
  have hRU := orderedRationalPathReadout_measurable pathsU hEvalU
  have hR := orderedRationalPathReadout_measurable paths hEval
  have hU (n h : ℕ) := orderedHardRectSpinCylinderConvergence_of_multitime n h g u μu pathsU
    hRU hJumpU hConvU
  have hP (t : ℝ) (_ : t∈Set.Ioc 0 v) (k : ℕ) (pos : Fin k→ℕ) :
      ∀ᶠ r in atTop,Nonempty (OrderedCenteredSparseCylinderConvergence r true g v t k pos
        (μp.map (fun w=>orderedWorldlineRationalRead (paths w)))) :=
    Eventually.of_forall (fun r=>⟨orderedCenteredSparseCylinderConvergence_of_multitime r true g v t k pos
      μp paths hR hJumpP hConvP⟩)
  have hM (t : ℝ) (_ : t∈Set.Ioc 0 v) (k : ℕ) (pos : Fin k→ℕ) :
      ∀ᶠ r in atTop,Nonempty (OrderedCenteredSparseCylinderConvergence r false g v t k pos
        (μm.map (fun w=>orderedWorldlineRationalRead (paths w)))) :=
    Eventually.of_forall (fun r=>⟨orderedCenteredSparseCylinderConvergence_of_multitime r false g v t k pos
      μm paths hR hJumpM hConvM⟩)
  exact tfim_CKG_both_exponential_from_localCylinderLimits K u v p a A g hu huv hvK hg hp ha hA
    μu pathsU hσu hMeanu hTranslateu hEvalU hLeftU hJumpU hU
    μFK hFreeFK wired hEqual addresses read hRead
    μf μp μm hFreeColor hPlusColor hMinusColor paths X hz hzb hX hXb hmp hmm hGHS
    hEval hLeftP hLeftM hJumpP hJumpM hRemote hStatP hStatM hP hM hPureP hPureM hLocal

end TFIMCKG
