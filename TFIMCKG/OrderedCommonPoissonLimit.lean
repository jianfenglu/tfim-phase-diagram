module

public import TFIMCKG.OrderedPoissonMoments
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weighted convergence on a common marked-count probability space.
This module makes the probability-space requirement explicit: the
deterministic and finite-product estimates are independent of the
construction of that common point process. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

def commonPoissonFKMean (μ : Measure Ω) (k : Ω → ℕ) (f : Ω → ℝ) : ℝ :=
  (∫ ω, (2:ℝ)^(k ω)*f ω ∂μ) / (∫ ω, (2:ℝ)^(k ω) ∂μ)

/-- A single Poisson-count domination works on the common probability
space, for every mesh. Eventual samplewise equality uses the deterministic
marked connectivity and cluster correspondence. The hypotheses deliberately
do not assert an independent construction of the common point process. -/
theorem tendsto_commonPoissonFKMean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (rate : ℝ≥0) (N : Ω → ℕ) (hN : HasLaw N (poissonMeasure rate) μ)
    (base : ℕ) (k : ℕ → Ω → ℕ) (kInf : Ω → ℕ)
    (f : ℕ → Ω → ℝ) (fInf : Ω → ℝ)
    (hk : ∀ m, Measurable (k m)) (hkInf : Measurable kInf)
    (hf : ∀ m, Measurable (f m))
    (hkBound : ∀ m, ∀ᵐ ω ∂μ, k m ω ≤ base+N ω)
    (hkInfBound : ∀ᵐ ω ∂μ, kInf ω ≤ base+N ω)
    (hfBound : ∀ m, ∀ᵐ ω ∂μ, |f m ω| ≤ 1)
    (he : ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, k m ω = kInf ω ∧ f m ω = fInf ω) :
    Tendsto (fun m => commonPoissonFKMean μ (k m) (f m)) atTop
      (𝓝 (commonPoissonFKMean μ kInf fInf)) := by
  let W (a : Ω → ℕ) := fun ω => (2:ℝ)^(a ω)
  let B := fun ω => (2:ℝ)^base * (2:ℝ)^(N ω)
  have hbi : Integrable B μ := (hN.integrable_comp (poissonMeasure_powMoment rate 2 (by norm_num)).1).const_mul _
  have hW (a : Ω → ℕ) (ha : Measurable a) : Measurable (W a) :=
    (measurable_of_countable (fun n : ℕ => (2:ℝ)^n)).comp ha
  have hBd (a : Ω → ℕ) (ha : ∀ᵐ ω ∂μ, a ω ≤ base+N ω) :
      ∀ᵐ ω ∂μ, ‖W a ω‖ ≤ B ω := by
    filter_upwards [ha] with ω hω
    dsimp only [W,B]
    rw [Real.norm_of_nonneg (by positivity),← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hω
  have hNumBd (m : ℕ) : ∀ᵐ ω ∂μ, ‖W (k m) ω*f m ω‖ ≤ B ω := by
    filter_upwards [hBd (k m) (hkBound m),hfBound m] with ω hω hbound
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hbound)).trans hω
  have hlim_num : ∀ᵐ ω ∂μ, Tendsto (fun m => W (k m) ω * f m ω) atTop (𝓝 (W kInf ω * fInf ω)) := by
    filter_upwards [he] with ω hω
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hω] with m ⟨hkm,hfm⟩
    simp [W,hkm,hfm]
  have hlim_den : ∀ᵐ ω ∂μ, Tendsto (fun m => W (k m) ω) atTop (𝓝 (W kInf ω)) := by
    filter_upwards [he] with ω hω
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hω] with m ⟨hkm,_⟩
    simp [W,hkm]
  have hnum := tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun m => ((hW _ (hk m)).mul (hf m)).aestronglyMeasurable)
      (Eventually.of_forall hNumBd) hbi hlim_num
  have hden := tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun m => (hW _ (hk m)).aestronglyMeasurable)
      (Eventually.of_forall fun m => hBd (k m) (hkBound m)) hbi hlim_den
  have hpos : (1:ℝ) ≤ ∫ ω, W kInf ω ∂μ := by
    have hi : Integrable (W kInf) μ := hbi.mono' (hW _ hkInf).aestronglyMeasurable (hBd _ hkInfBound)
    have h := integral_mono_of_nonneg (μ := μ) (f := fun _ => (1:ℝ)) (g := W kInf)
      (ae_of_all _ fun _ => zero_le_one) hi (ae_of_all _ fun _ => one_le_pow₀ (by norm_num))
    simpa using h
  exact hnum.div hden (by linarith)

end TFIMCKG
