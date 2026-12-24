module
public import TFIMCKG.OrderedSparseRationalColumnDLR

/-! Actual paired ordered CKG endpoint without all-outcome measurability
premises for integrated columns. The same physical columns are used a.e. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal ENNReal Topology Interval

variable {Ω Ξ Ωu : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Ωu]

theorem tfim_CKG_both_exponential_from_multitimeCylinderMeasurableVersions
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
    (paths : Ω→(ℤ×ℤ)→ℝ→Bool) (X : Ω→ℝ)
    (hX : Measurable X) (hXb : ∀ ω, |X ω|≤1)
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
    (hLocal : OrderedSparseActualLocalPhaseLimits μf μp (orderedSparsePhysicalColumn paths) X v (g:ℝ)) :
    OrderedGaussianExponentialSlowdown .periodic K (g:ℝ) ∧
      OrderedGaussianExponentialSlowdown .free K (g:ℝ) := by
  let z := orderedSparseRationalColumn paths
  have hv : 0≤v := hu.trans huv.le
  have hRU := orderedRationalPathReadout_measurable pathsU hEvalU
  have hU (n h : ℕ) := orderedHardRectSpinCylinderConvergence_of_multitime n h g u μu pathsU
    hRU hJumpU hConvU
  let specU := orderedRectActualSignedDLRSpec_of_localLimits g u μu pathsU
    hEvalU hLeftU hJumpU hU
  let DLRu := orderedRectPlusDLR_of_actualSigned μu pathsU u hu g hg specU
  have hσu := orderedPhysicalSpatialSpin_integrable_of_eval μu pathsU hEvalU
  have hBoundu : ∀ᵐ w ∂μu,orderedPhysicalSpatialSpin pathsU (0,0) w≤1 := ae_of_all _
    (fun w=> by unfold orderedPhysicalSpatialSpin; cases pathsU w (0,0) 0 <;> norm_num [spin])
  let DLRp := orderedSparseRationalColumnDLR_of_multitime true g hg v hv μp paths
    hEval hLeftP hJumpP hStatP hConvP
  let DLRm := orderedSparseRationalColumnDLR_of_multitime false g hg v hv μm paths
    hEval hLeftM hJumpM hStatM hConvM
  have hMix := orderedInfiniteFK_free_eq_half_plus_minus μFK wired hEqual hFreeFK.inside
    addresses read hRead μf μp μm hFreeColor hPlusColor hMinusColor
  have hJumpF : orderedPhysicalWorldlineSupport μf paths := by
    intro x
    rw [hMix,Measure.ae_ennreal_smul_measure_iff (by norm_num : (1/2:ℝ≥0∞)≠0),ae_add_measure_iff]
    exact ⟨hJumpP x,hJumpM x⟩
  have hTest (μ : Measure Ω) (hs : orderedPhysicalWorldlineSupport μ paths)
      (t : ℝ) (k : ℕ) (pos : Fin k→ℕ) (b : Bool) :
      (∫ w,orderedSparseInsertedObservable z X t k pos b w ∂μ)=
      ∫ w,orderedSparseInsertedObservable (orderedSparsePhysicalColumn paths) X t k pos b w ∂μ := by
    apply integral_congr_ae
    filter_upwards [orderedSparseRationalColumnTilt_ae_eq μ paths hs t k pos] with w hw
    unfold orderedSparseInsertedObservable
    exact congrArg (fun x : ℝ => (if b then X w else 1)*x) hw
  have hL : OrderedSparseActualLocalPhaseLimits μf μp z X v (g:ℝ) := by
    constructor
    · intro t ht k pos hi b
      rw [hTest μp hJumpP t k pos b]
      exact hLocal.plus t ht k pos hi b
    · intro t ht k pos hi b
      rw [hTest μf hJumpF t k pos b]
      exact hLocal.free t ht k pos hi b
  exact tfim_CKG_both_exponential_from_registered_ordered_one_point K (g:ℝ) u v p a A
    hu huv hvK hg hp ha hA μu (orderedPhysicalSpatialSpin pathsU)
    hσu hBoundu hMeanu hTranslateu DLRu μFK hFreeFK wired hEqual addresses read hRead
    μf μp μm hFreeColor hPlusColor hMinusColor z X
    (orderedSparseRationalColumn_measurable paths hEval) (orderedSparseRationalColumn_abs_le paths)
    hX hXb
    ((integral_congr_ae (orderedSparseRationalColumn_ae_eq μp paths hJumpP 0)).trans hmp)
    ((integral_congr_ae (orderedSparseRationalColumn_ae_eq μm paths hJumpM 0)).trans hmm)
    (orderedSparseMeshGHS_of_finite_GHS v (g:ℝ) hv hg hGHS) DLRp DLRm hL

end TFIMCKG
