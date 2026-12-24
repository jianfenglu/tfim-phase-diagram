module
public import TFIMCKG.OrderedPureDLRClustering

/-! Physical DLR input in the form actually used by the sparse line
argument: an exterior filtration, one-column stationarity, and the
one-sided finite pure-box envelope for each bounded local tilt.
No clustering or spatial decay rate is a premise. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

def orderedSparseSignedTest (z : ℕ→Ω→ℝ) (t : ℝ) (k : ℕ) (P : Fin k→ℕ)
    (upper : Bool) (ω : Ω) : ℝ :=
  if upper then orderedSparseColumnTilt z t k P ω else -orderedSparseColumnTilt z t k P ω

/-- The plus envelope acts on the increasing tilt itself; in the minus
phase the lower envelope is equivalently the upper envelope of its
negative. The finite-box value may depend on the local test. -/
structure OrderedSparsePhysicalDLR (μ : Measure Ω) (z : ℕ→Ω→ℝ) (v : ℝ) (upper : Bool) where
  outside : ℕ→MeasurableSpace Ω
  sub : ∀ R, outside R≤m₀
  remote : ∀ R, ∀ᶠ j in atTop, @Measurable Ω ℝ (outside R) _ (z j)
  columnStationary : ∀ j, Measure.map (z j) μ = Measure.map (z 0) μ
  envelope : ∀ t ∈ Set.Ioc 0 v, ∀ k (P : Fin k→ℕ),
    ∃ c : ℕ→ℝ,
      Tendsto c atTop (𝓝 (∫ω, orderedSparseSignedTest z t k P upper ω ∂μ)) ∧
      ∀ᶠ R in atTop, ∀ᵐ ω ∂μ,
        μ[orderedSparseSignedTest z t k P upper | outside R] ω≤c R

theorem orderedPureOneColumnClustering_of_physical_DLR
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : ℕ→Ω→ℝ)
    (hz : ∀ j, Measurable (z j)) (hzb : ∀ j ω, |z j ω|≤1)
    (v t : ℝ) (ht : t∈Set.Ioc 0 v) (upper : Bool)
    (D : OrderedSparsePhysicalDLR μ z v upper) :
    OrderedPureOneColumnClustering μ z t := by
  intro k P
  let F := orderedSparseColumnTilt z t k P
  let W (j : ℕ) (ω : Ω) := Real.exp (t*z j ω)
  let w := ∫ω, W 0 ω ∂μ
  let C := Real.exp |t|
  have hF : Integrable F μ := by
    apply (integrable_const (Real.exp (|t| * (k:ℝ)))).mono'
      (orderedSparseColumnTilt_measurable z hz t k P).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      have h := orderedSparseColumnTilt_mem_Icc z hzb t k P ω
      rw [Real.norm_eq_abs,abs_of_pos ((Real.exp_pos _).trans_le h.1)]
      exact h.2
  have hW (j : ℕ) : AEStronglyMeasurable (W j) μ :=
    (Real.measurable_exp.comp ((hz j).const_mul t)).aestronglyMeasurable
  have hWb (j : ℕ) : ∀ᵐ ω ∂μ, |W j ω|≤C := by
    apply ae_of_all
    intro ω
    change |Real.exp (t*z j ω)|≤Real.exp |t|
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |t*z j ω| := le_abs_self _
      _ = |t| * |z j ω| := abs_mul _ _
      _ ≤ |t| := mul_le_of_le_one_right (abs_nonneg _) (hzb j ω)
  have hWt (j : ℕ) : (∫ω, W j ω ∂μ)=w := by
    let φ (x : ℝ) := Real.exp (t*x)
    have hφ : StronglyMeasurable φ :=
      (Real.measurable_exp.comp (measurable_id.const_mul t)).stronglyMeasurable
    calc
      _ = ∫ x, φ x ∂Measure.map (z j) μ :=
        (integral_map_of_stronglyMeasurable (hz j) hφ).symm
      _ = ∫ x, φ x ∂Measure.map (z 0) μ := by rw [D.columnStationary j]
      _ = w := integral_map_of_stronglyMeasurable (hz 0) hφ
  have hRemote (R : ℕ) : ∀ᶠ j in atTop, AEStronglyMeasurable[D.outside R] (W j) μ := by
    filter_upwards [D.remote R] with j hj
    exact (Real.measurable_exp.comp (hj.const_mul t)).stronglyMeasurable.aestronglyMeasurable
  obtain ⟨c,hc,hcmp⟩ := D.envelope t ht k P
  cases upper
  · have hSigned : orderedSparseSignedTest z t k P false = -F := by
      funext ω
      simp [orderedSparseSignedTest,F]
    rw [hSigned] at hc hcmp
    have h := (orderedPureDLR_clustering_of_condExp_upper μ D.outside D.sub (-F) hF.neg
      W C (Real.exp_pos _).le hW hWb w hWt hRemote c hc hcmp).neg
    simpa only [Pi.neg_apply,neg_mul,integral_neg,neg_neg,F,W,w] using h
  · have hSigned : orderedSparseSignedTest z t k P true = F := by
      funext ω
      simp [orderedSparseSignedTest,F]
    rw [hSigned] at hc hcmp
    exact orderedPureDLR_clustering_of_condExp_upper μ D.outside D.sub F hF
      W C (Real.exp_pos _).le hW hWb w hWt hRemote c hc hcmp

end TFIMCKG
