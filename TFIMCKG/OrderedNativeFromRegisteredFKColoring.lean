module
public import TFIMCKG.OrderedPhysicalDLRWithInfiniteFK
public import TFIMCKG.OrderedPhysicalSparseMixtureFromColoring

/-! Paired native slowdown with the phase mixture derived from one
registered free/wired continuum geometry at the comparison coupling.
Ordinary local limits and all genuine static inputs remain explicit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem tfim_CKG_both_exponential_from_registered_free_wired_coloring
    (K g u v p a A : ℝ) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<g)
    (hp : 0<p) (ha : 0<a) (hA : 0<A)
    (hPin : ∀ n k : ℕ, ∀ x∈Set.Icc u v, ∀ y (i : ℕ), i≤k+1 →
      p≤rectPinMean n k x g (rectPinColumn n k y i))
    (μFK : Measure Ξ) [IsProbabilityMeasure μFK]
    (hFreeFK : OrderedInfiniteFreeAxialFK v g (hu.trans huv.le) hg μFK A)
    (wired : Measure Ξ) (hEqual : μFK=wired)
    (addresses : OrderedInfiniteFKColorAddresses μFK hFreeFK.inside)
    (read : (OrderedContinuumFKPoint→Bool)→Ω) (hRead : Measurable read)
    (μf μp μm : Measure Ω) [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (hFreeColor : μf=Measure.map (read∘orderedInfiniteFKPaint hFreeFK.inside addresses.address)
      ((μFK.prod orderedFKFairColorTape).prod orderedFKFairBitLaw))
    (hPlusColor : μp=Measure.map
      (fun y => read (orderedInfiniteFKPaint hFreeFK.inside addresses.address (y,true)))
      (wired.prod orderedFKFairColorTape))
    (hMinusColor : μm=Measure.map
      (fun y => read (orderedInfiniteFKPaint hFreeFK.inside addresses.address (y,false)))
      (wired.prod orderedFKFairColorTape))
    (z : ℕ→Ω→ℝ) (X : Ω→ℝ)
    (hz : ∀ j, Measurable (z j)) (hzb : ∀ j ω, |z j ω|≤1)
    (hX : Measurable X) (hXb : ∀ ω, |X ω|≤1)
    (hmp : (∫ω, z 0 ω ∂μp)=a) (hmm : (∫ω, z 0 ω ∂μm)=-a)
    (hGHS : OrderedSparseMeshGHS v g)
    (DLRp : OrderedSparsePhysicalDLR μp z v true)
    (DLRm : OrderedSparsePhysicalDLR μm z v false)
    (hLocal : OrderedSparseActualLocalPhaseLimits μf μp z X v g) :
    OrderedGaussianExponentialSlowdown .periodic K g ∧
      OrderedGaussianExponentialSlowdown .free K g := by
  have hMix := orderedInfiniteFK_free_eq_half_plus_minus μFK wired hEqual
    hFreeFK.inside addresses read hRead μf μp μm hFreeColor hPlusColor hMinusColor
  have hPhase := orderedSparsePhysicalPhaseLimits_of_half_mixture μf μp μm
    z X hz hzb hX hXb v g hLocal hMix
  exact tfim_CKG_both_exponential_from_physical_DLR_and_free_FK K g u v p a A
    hu huv hvK hg hp ha hA hPin μFK hFreeFK μp μm z X hz hzb hX hXb
    hmp hmm hGHS DLRp DLRm hPhase

end TFIMCKG
