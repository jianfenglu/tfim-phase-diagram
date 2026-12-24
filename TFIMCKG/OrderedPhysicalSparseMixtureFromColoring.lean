module
public import TFIMCKG.OrderedInfiniteFKColorMixture
public import TFIMCKG.OrderedIntermediateFromPhysicalDLR

/-! The exact half-mixture applies to the actual local raw tests required
by the ordered sparse field removal. Local thermodynamic convergence to
the actual free/plus laws is a separate physical input. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped ENNReal Classical Topology Interval

variable {Ω : Type*} [MeasurableSpace Ω]

theorem orderedSparseInsertedObservable_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (z : ℕ→Ω→ℝ) (X : Ω→ℝ) (hz : ∀ i, Measurable (z i)) (hzb : ∀ i ω, |z i ω|≤1)
    (hX : Measurable X) (hXb : ∀ ω, |X ω|≤1)
    (t : ℝ) (k : ℕ) (P : Fin k→ℕ) (b : Bool) :
    Integrable (orderedSparseInsertedObservable z X t k P b) μ := by
  let W := orderedSparseColumnTilt z t k P
  let U := fun ω => if b then X ω else 1
  have hW := orderedSparseColumnTilt_measurable z hz t k P
  have hU : Measurable U := by cases b <;> simp [U,hX]
  have hUb (ω : Ω) : |U ω|≤1 := by cases b <;> simp [U,hXb]
  change Integrable (fun ω => U ω*W ω) μ
  apply (integrable_const (Real.exp (|t| * (k:ℝ)))).mono' (hU.mul hW).aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    have hWb := orderedSparseColumnTilt_mem_Icc z hzb t k P ω
    have hWpos : 0<W ω := (Real.exp_pos _).trans_le hWb.1
    rw [Real.norm_eq_abs]
    change |U ω*W ω|≤Real.exp (|t| * (k:ℝ))
    rw [abs_mul,abs_of_pos hWpos]
    exact (mul_le_of_le_one_left hWpos.le (hUb ω)).trans hWb.2

theorem orderedIntegral_half_phase_mixture (μf μp μm : Measure Ω) (F : Ω→ℝ)
    (hFₚ : Integrable F μp) (hFₘ : Integrable F μm)
    (hMix : μf=(1/2:ℝ≥0∞) • (μp+μm)) :
    (∫ω,F ω ∂μf)=((∫ω,F ω ∂μp)+(∫ω,F ω ∂μm))/2 := by
  rw [hMix,integral_smul_measure,integral_add_measure hFₚ hFₘ]
  norm_num [smul_eq_mul]
  ring

/-- This record is the two ordinary local convergence statements, not
convergence to a preassumed half-sum and not convergence under tilted
normalized boxes. The functions tested are the existing raw tests. -/
structure OrderedSparseActualLocalPhaseLimits
    (μf μp : Measure Ω) (z : ℕ→Ω→ℝ) (X : Ω→ℝ) (v g : ℝ) : Prop where
  plus : ∀ t∈Set.Ioc 0 v, ∀ k (P : Fin k→ℕ), Function.Injective P → ∀ b : Bool,
    Tendsto (fun R => orderedSparseCanonicalQuantumRawPlus R k P v g t b)
      atTop (𝓝 (∫ω, orderedSparseInsertedObservable z X t k P b ω ∂μp))
  free : ∀ t∈Set.Ioc 0 v, ∀ k (P : Fin k→ℕ), Function.Injective P → ∀ b : Bool,
    Tendsto (fun R => orderedSparseCanonicalQuantumRawFree R k P v g t b)
      atTop (𝓝 (∫ω, orderedSparseInsertedObservable z X t k P b ω ∂μf))

def orderedSparsePhysicalPhaseLimits_of_half_mixture
    (μf μp μm : Measure Ω) [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (z : ℕ→Ω→ℝ) (X : Ω→ℝ) (hz : ∀ i, Measurable (z i)) (hzb : ∀ i ω, |z i ω|≤1)
    (hX : Measurable X) (hXb : ∀ ω, |X ω|≤1)
    (v g : ℝ) (hLocal : OrderedSparseActualLocalPhaseLimits μf μp z X v g)
    (hMix : μf=(1/2:ℝ≥0∞) • (μp+μm)) :
    OrderedSparsePhysicalPhaseLimits μp μm z X v g where
  plus := hLocal.plus
  free := by
    intro t ht k P hP b
    let F := orderedSparseInsertedObservable z X t k P b
    have hₚ : Integrable F μp := orderedSparseInsertedObservable_integrable μp z X hz hzb hX hXb t k P b
    have hₘ : Integrable F μm := orderedSparseInsertedObservable_integrable μm z X hz hzb hX hXb t k P b
    have h := hLocal.free t ht k P hP b
    rw [show (∫ω, F ω ∂μf)=_ from orderedIntegral_half_phase_mixture μf μp μm F hₚ hₘ hMix] at h
    exact h

end TFIMCKG
