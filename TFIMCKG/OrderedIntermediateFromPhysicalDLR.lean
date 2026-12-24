module
public import TFIMCKG.OrderedPhysicalSparseDLRBridge
public import TFIMCKG.OrderedSparseRawMomentLimit
public import TFIMCKG.OrderedIntermediatePhysicalEquilibrium

/-! Close the already verified ordered chain from explicit physical
equilibrium inputs. In particular neither clustering, field removal,
nor an infrared rate of any kind appears as a hypothesis. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

variable {Ω : Type*} [MeasurableSpace Ω]

def orderedSparseInsertedObservable (z : ℕ→Ω→ℝ) (X : Ω→ℝ)
    (t : ℝ) (k : ℕ) (P : Fin k→ℕ) (includeSpin : Bool) (ω : Ω) : ℝ :=
  (if includeSpin then X ω else 1) * orderedSparseColumnTilt z t k P ω

/-- The four local expectations are evaluated before any normalized
tilted means: the two free limits are half-sums in the zero-line phases. -/
structure OrderedSparsePhysicalPhaseLimits
    (μp μm : Measure Ω) (z : ℕ→Ω→ℝ) (X : Ω→ℝ) (v g : ℝ) : Prop where
  plus : ∀ t∈Set.Ioc 0 v, ∀ k (P : Fin k→ℕ), Function.Injective P → ∀ b : Bool,
    Tendsto (fun R => orderedSparseCanonicalQuantumRawPlus R k P v g t b)
      atTop (𝓝 (∫ω, orderedSparseInsertedObservable z X t k P b ω ∂μp))
  free : ∀ t∈Set.Ioc 0 v, ∀ k (P : Fin k→ℕ), Function.Injective P → ∀ b : Bool,
    Tendsto (fun R => orderedSparseCanonicalQuantumRawFree R k P v g t b)
      atTop (𝓝 (((∫ω, orderedSparseInsertedObservable z X t k P b ω ∂μp) +
        (∫ω, orderedSparseInsertedObservable z X t k P b ω ∂μm))/2))

theorem tfim_CKG_both_exponential_from_physical_DLR
    (K g u v p q a : ℝ) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<g)
    (hp : 0<p) (hq : 0<q) (ha : 0<a)
    (hPin : ∀ n k : ℕ,∀ x∈Set.Icc u v,∀ y (i : ℕ),i≤k+1 →
      p≤rectPinMean n k x g (rectPinColumn n k y i))
    (hAxial : OrderedAxialBornLimitLower v g q)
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
      OrderedGaussianExponentialSlowdown .free K g := by
  apply tfim_CKG_both_exponential_from_equilibrium_limits K g u v p q hu huv hvK hg
    hp hq hPin _ hAxial
  intro s hs
  apply orderedCanonicalLineResponse_of_one_column_clustering μp μm z X
    v g a s hg ha hs.1 hz hzb hX hXb hmp hmm hGHS
  · intro t ht
    have htv : t∈Set.Ioc 0 v := ⟨ht.1,ht.2.trans hs.2⟩
    exact ⟨orderedPureOneColumnClustering_of_physical_DLR μp z hz hzb v t htv true DLRp,
      orderedPureOneColumnClustering_of_physical_DLR μm z hz hzb v t htv false DLRm⟩
  · intro t ht k P hP
    have htv : t∈Set.Ioc 0 v := ⟨ht.1,ht.2.trans hs.2⟩
    refine ⟨orderedSparseRawBoxMoments_of_quantum_thermodynamic v g t hg k P _ _ _ _ ?_ ?_ ?_ ?_⟩
    · simpa [orderedSparseInsertedObservable] using Phase.plus t htv k P hP false
    · simpa [orderedSparseInsertedObservable] using Phase.plus t htv k P hP true
    · simpa [orderedSparseInsertedObservable] using Phase.free t htv k P hP false
    · simpa [orderedSparseInsertedObservable] using Phase.free t htv k P hP true

end TFIMCKG
