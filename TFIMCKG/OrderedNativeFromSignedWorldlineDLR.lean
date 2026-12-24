module
public import TFIMCKG.OrderedSparseActualSignedDLR
public import TFIMCKG.OrderedNativeFromPlusOnePoint

/-! Paired native slowdown under the ordinary signed worldline Gibbs
specification. All three previously separate physical domination
records are constructed, not supplied as premises. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal Topology Interval

variable {Ω Ξ Ωu : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Ωu]

theorem tfim_CKG_both_exponential_from_signed_worldline_DLR
    (K u v p a A : ℝ) (g : ℝ≥0) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<(g:ℝ))
    (hp : 0<p) (ha : 0<a) (hA : 0<A)
    (μu : Measure Ωu) [IsProbabilityMeasure μu]
    (pathsU : Ωu→(ℤ×ℤ)→ℝ→Bool)
    (hσu : ∀ x,Integrable (orderedPhysicalSpatialSpin pathsU x) μu)
    (hMeanu : (∫ω,orderedPhysicalSpatialSpin pathsU (0,0) ω ∂μu)=p)
    (hTranslateu : ∀ x,(∫ω,orderedPhysicalSpatialSpin pathsU x ω ∂μu)=
      (∫ω,orderedPhysicalSpatialSpin pathsU (0,0) ω ∂μu))
    (specU : OrderedRectActualSignedDLRSpec μu pathsU u g)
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
    (specP : OrderedSparseActualSignedDLRSpec μp paths v g)
    (specM : OrderedSparseActualSignedDLRSpec μm paths v g)
    (hPureP : ∀ t∈Set.Ioc 0 v,∀ k (P : Fin k→ℕ),
      Tendsto (orderedSparseSignedBoxMoment v g t k P true) atTop
        (𝓝 (∫w,orderedSparseColumnTilt (orderedSparsePhysicalColumn paths) t k P w ∂μp)))
    (hPureM : ∀ t∈Set.Ioc 0 v,∀ k (P : Fin k→ℕ),
      Tendsto (orderedSparseSignedBoxMoment v g t k P false) atTop
        (𝓝 (∫w,orderedSparseColumnTilt (orderedSparsePhysicalColumn paths) t k P w ∂μm)))
    (hLocal : OrderedSparseActualLocalPhaseLimits μf μp (orderedSparsePhysicalColumn paths) X v (g:ℝ)) :
    OrderedGaussianExponentialSlowdown .periodic K (g:ℝ) ∧
      OrderedGaussianExponentialSlowdown .free K (g:ℝ) := by
  have hBoundu : ∀ᵐ w ∂μu,orderedPhysicalSpatialSpin pathsU (0,0) w≤1 := ae_of_all _
    (fun w=> by unfold orderedPhysicalSpatialSpin; cases pathsU w (0,0) 0 <;> norm_num [spin])
  let DLRu := orderedRectPlusDLR_of_actualSigned μu pathsU u hu g hg specU
  let DLRp := orderedSparsePhysicalDLR_of_actualSigned μp paths v (hu.trans huv.le) g hg true specP hPureP
  let DLRm := orderedSparsePhysicalDLR_of_actualSigned μm paths v (hu.trans huv.le) g hg false specM hPureM
  exact tfim_CKG_both_exponential_from_registered_ordered_one_point K (g:ℝ) u v p a A
    hu huv hvK hg hp ha hA μu (orderedPhysicalSpatialSpin pathsU)
    hσu hBoundu hMeanu hTranslateu DLRu μFK hFreeFK wired hEqual addresses read hRead
    μf μp μm hFreeColor hPlusColor hMinusColor (orderedSparsePhysicalColumn paths) X
    hz hzb hX hXb hmp hmm hGHS DLRp DLRm hLocal

end TFIMCKG
