module
public import TFIMCKG.OrderedIntermediateFromPhysicalDLR
public import TFIMCKG.OrderedInfiniteFreeAxialFloor

/-! The paired native ordered theorem with the axial seed supplied by
the actual infinite free FK input. The remaining physical assumptions
are the finite GHS inequality, pin domination, pure DLR envelopes,
and thermodynamic local plus/free mixture limits. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem tfim_CKG_both_exponential_from_physical_DLR_and_free_FK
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
    (hGHS : OrderedSparseMeshGHS v g)
    (DLRp : OrderedSparsePhysicalDLR μp z v true)
    (DLRm : OrderedSparsePhysicalDLR μm z v false)
    (Phase : OrderedSparsePhysicalPhaseLimits μp μm z X v g) :
    OrderedGaussianExponentialSlowdown .periodic K g ∧
      OrderedGaussianExponentialSlowdown .free K g :=
  tfim_CKG_both_exponential_from_physical_DLR K g u v p (A^2) a hu huv hvK hg
    hp (pow_pos hA _) ha hPin
    (orderedAxialBornLimitLower_of_infinite_free_FK v g A (hu.trans huv.le) hg hA.le μFK hFreeFK)
    μp μm z X hz hzb hX hXb hmp hmm hGHS DLRp DLRm Phase

end TFIMCKG
