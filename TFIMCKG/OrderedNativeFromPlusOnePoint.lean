module
public import TFIMCKG.OrderedNativeFromRegisteredFKColoring
public import TFIMCKG.OrderedRectPinFloorFromPlus

/-! Native paired ordered endpoint from the registered physical FK
inputs and a positive one-point mean at the lower comparison coupling.
The uniform rectangle pin floor is derived, not assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

variable {Ω Ξ Ωu : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Ωu]

theorem tfim_CKG_both_exponential_from_registered_ordered_one_point
    (K g u v p a A : ℝ) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<g)
    (hp : 0<p) (ha : 0<a) (hA : 0<A)
    (μu : Measure Ωu) [IsProbabilityMeasure μu]
    (σu : (ℤ×ℤ)→Ωu→ℝ)
    (hσu : ∀ x,Integrable (σu x) μu)
    (hBoundu : ∀ᵐ ω ∂μu, σu (0,0) ω≤1)
    (hMeanu : (∫ω, σu (0,0) ω ∂μu)=p)
    (hTranslateu : ∀ x,(∫ω, σu x ω ∂μu)=(∫ω, σu (0,0) ω ∂μu))
    (DLRu : OrderedRectPlusDLR μu σu u g)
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
  have hPin := orderedRectPinFloor_of_one_point_plus μu σu hσu hBoundu p u v g hu hg
    hMeanu hTranslateu DLRu
  exact tfim_CKG_both_exponential_from_registered_free_wired_coloring K g u v p a A
    hu huv hvK hg hp ha hA hPin μFK hFreeFK wired hEqual addresses read hRead μf μp μm
    hFreeColor hPlusColor hMinusColor z X hz hzb hX hXb hmp hmm hGHS DLRp DLRm hLocal

end TFIMCKG
