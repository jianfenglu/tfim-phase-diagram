module
public import TFIMCKG.OrderedAmbientRawInsertionLimit

/-! Exact physical center-spin endpoint. Raw sparse moments are obtained
from ordinary plus and free multitime convergence at the same coupling. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal ENNReal Topology Interval

variable {Ω Ξ Ωu : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Ωu]

theorem tfim_CKG_both_exponential_from_ordinaryMultitimePhaseLimits
    [∀ r i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    [∀ n h i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (K u v p a A : ℝ) (g : ℝ≥0) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<(g:ℝ))
    (hp : 0<p) (ha : 0<a) (hA : 0<A)
    (μu : Measure Ωu) [IsProbabilityMeasure μu]
    (pathsU : Ωu→(ℤ×ℤ)→ℝ→Bool)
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
    (paths : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hmp : (∫ω,orderedSparsePhysicalColumn paths 0 ω ∂μp)=a)
    (hmm : (∫ω,orderedSparsePhysicalColumn paths 0 ω ∂μm)=-a)
    (hGHS : OrderedFiniteFerromagneticIsingGHS)
    (hEval : ∀ x (s : OrderedUnitWorldlineTime), Measurable (fun w=>paths w x s.val))
    (hLeftP : ∀ᵐ w ∂μp,∀ x,OrderedWorldlineLeftRegular (paths w x))
    (hLeftM : ∀ᵐ w ∂μm,∀ x,OrderedWorldlineLeftRegular (paths w x))
    (hJumpP : orderedPhysicalWorldlineSupport μp paths)
    (hJumpM : orderedPhysicalWorldlineSupport μm paths)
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
    (hConvF : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R .free g v false)
      (μf.map (fun w=>orderedWorldlineRationalRead (paths w)))) :
    OrderedGaussianExponentialSlowdown .periodic K (g:ℝ) ∧
      OrderedGaussianExponentialSlowdown .free K (g:ℝ) := by
  let X := orderedPhysicalSpatialSpin paths (0,0)
  have h0 : Measurable (fun w=>paths w (0,0) 0) := hEval (0,0) ⟨0,by norm_num⟩
  have hX : Measurable X := (measurable_of_countable spin).comp h0
  have hXb (w : Ω) : |X w|≤1 := by
    change |spin (paths w (0,0) 0)|≤1
    cases paths w (0,0) 0 <;> norm_num [spin]
  have hMix := orderedInfiniteFK_free_eq_half_plus_minus μFK wired hEqual hFreeFK.inside
    addresses read hRead μf μp μm hFreeColor hPlusColor hMinusColor
  let _ : IsFiniteMeasure μf := ⟨by rw [hMix]; norm_num [Measure.smul_apply,Measure.add_apply]⟩
  have hJumpF : orderedPhysicalWorldlineSupport μf paths := by
    intro x
    rw [hMix,Measure.ae_ennreal_smul_measure_iff (by norm_num : (1/2:ℝ≥0∞)≠0),ae_add_measure_iff]
    exact ⟨hJumpP x,hJumpM x⟩
  have hR := orderedRationalPathReadout_measurable paths hEval
  have hLocal : OrderedSparseActualLocalPhaseLimits μf μp (orderedSparsePhysicalColumn paths) X v (g:ℝ) := by
    constructor
    · intro t ht k pos hi b
      exact orderedCanonicalRawSparse_tendsto_of_multitime true g hg v t k pos hi b μp paths
        hR hJumpP hConvP
    · intro t ht k pos hi b
      exact orderedCanonicalRawSparse_tendsto_of_multitime false g hg v t k pos hi b μf paths
        hR hJumpF hConvF
  exact tfim_CKG_both_exponential_from_multitimeCylinderMeasurableVersions K u v p a A g hu huv hvK hg hp ha hA
    μu pathsU hMeanu hTranslateu hEvalU hLeftU hJumpU hConvU
    μFK hFreeFK wired hEqual addresses read hRead μf μp μm hFreeColor hPlusColor hMinusColor
    paths X hX hXb hmp hmm hGHS hEval hLeftP hLeftM hJumpP hJumpM hStatP hStatM hConvP hConvM hLocal

end TFIMCKG
