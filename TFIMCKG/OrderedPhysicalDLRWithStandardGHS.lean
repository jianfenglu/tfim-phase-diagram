module
public import TFIMCKG.OrderedPhysicalDLRWithInfiniteFK
public import TFIMCKG.OrderedSparseMeshFromGHS

/-! Native ordered endpoint with the actual canonical sparse line
comparison discharged from standard finite ferromagnetic GHS. Separate
infinite-volume FK, phase and pure DLR suppliers are unchanged. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem tfim_CKG_both_exponential_from_standard_GHS_DLR_free_FK
    (K g u v p a A : ℝ) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<g)
    (hp : 0<p) (ha : 0<a) (hA : 0<A)
    (hPin : ∀ n k : ℕ, ∀ x∈Set.Icc u v, ∀ y (i : ℕ), i≤k+1 →
      p≤rectPinMean n k x g (rectPinColumn n k y i))
    (μFK : Measure Ξ) [IsProbabilityMeasure μFK]
    (hFreeFK : OrderedInfiniteFreeAxialFK v g (hu.trans huv.le) hg μFK A)
    (μp μm : Measure Ω) [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (z : ℕ→Ω→ℝ) (X : Ω→ℝ)
    (hz : ∀ j, Measurable (z j)) (hzb : ∀ j ω, |z j ω|≤1)
    (hX : Measurable X) (hXb : ∀ ω, |X ω|≤1)
    (hmp : (∫ω, z 0 ω ∂μp)=a) (hmm : (∫ω, z 0 ω ∂μm)=-a)
    (hGHS : OrderedFiniteFerromagneticIsingGHS)
    (DLRp : OrderedSparsePhysicalDLR μp z v true)
    (DLRm : OrderedSparsePhysicalDLR μm z v false)
    (Phase : OrderedSparsePhysicalPhaseLimits μp μm z X v g) :
    OrderedGaussianExponentialSlowdown .periodic K g ∧
      OrderedGaussianExponentialSlowdown .free K g :=
  tfim_CKG_both_exponential_from_physical_DLR_and_free_FK
    K g u v p a A hu huv hvK hg hp ha hA hPin μFK hFreeFK μp μm z X
    hz hzb hX hXb hmp hmm (orderedSparseMeshGHS_of_finite_GHS v g (hu.trans huv.le) hg hGHS)
    DLRp DLRm Phase

end TFIMCKG
