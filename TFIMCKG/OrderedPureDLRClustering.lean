module
public import TFIMCKG.OrderedSparsePhaseClustering
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The DLR step before sparse selections. A one-sided pure-boundary
envelope tending to the expectation suffices for L¹ conditional
convergence and then clustering against every uniformly bounded
remote observable. No decay rate or strong mixing input is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

theorem orderedPureDLR_l1_upper_envelope (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F Y : Ω→ℝ) (hY : Integrable Y μ) (c : ℝ)
    (hmean : (∫ω, Y ω ∂μ)=(∫ω, F ω ∂μ))
    (hYle : ∀ᵐ ω ∂μ, Y ω≤c) :
    (∫ω, |Y ω-(∫η, F η ∂μ)| ∂μ) ≤ 2*(c-(∫η, F η ∂μ)) := by
  let a := ∫η, F η ∂μ
  have ha : a≤c := by
    have hh := integral_mono_ae hY (integrable_const c) hYle
    simpa [hmean,a] using hh
  have h := integral_mono_ae ((hY.sub (integrable_const a)).abs)
    (((integrable_const c).sub hY).add (integrable_const (c-a)))
    (by
      filter_upwards [hYle] with ω hω
      change |Y ω-a| ≤ (c-Y ω)+(c-a)
      exact abs_le.mpr ⟨by linarith,by linarith⟩)
  change (∫ω, |Y ω-a| ∂μ) ≤ _
  refine h.trans ?_
  change (∫ω, (c-Y ω)+(c-a) ∂μ) ≤ 2*(c-a)
  have hAdd := integral_add ((integrable_const c).sub hY) (integrable_const (c-a))
  have hSub := integral_sub (integrable_const c) hY
  simp only [Pi.sub_apply] at hAdd
  rw [hAdd,hSub]
  -- the probability normalizer is one
  simp [hmean,a, two_mul]

/-- The one-sided comparison below is taken for the conditional
expectation given a physical box exterior. Its mean is unchanged. -/
theorem orderedPureDLR_clustering_of_condExp_upper (μ : Measure Ω) [IsProbabilityMeasure μ]
    (outside : ℕ → MeasurableSpace Ω) (hmeas : ∀ R,outside R≤m₀)
    (F : Ω→ℝ) (hF : Integrable F μ) (W : ℕ→Ω→ℝ)
    (C : ℝ) (hC : 0≤C) (hW : ∀ j,AEStronglyMeasurable (W j) μ)
    (hWb : ∀ j,∀ᵐ ω ∂μ, |W j ω|≤C) (w : ℝ)
    (hWt : ∀ j,(∫ω,W j ω ∂μ)=w)
    (hRemote : ∀ R, ∀ᶠ j in atTop, AEStronglyMeasurable[outside R] (W j) μ)
    (c : ℕ→ℝ) (hlimit : Tendsto c atTop (𝓝 (∫ω,F ω ∂μ)))
    (hUpper : ∀ᶠ R in atTop, ∀ᵐ ω ∂μ, μ[F | outside R] ω≤c R) :
    Tendsto (fun j => ∫ω,F ω*W j ω ∂μ) atTop (𝓝 ((∫ω,F ω ∂μ)*w)) := by
  let a := ∫ω,F ω ∂μ
  have hsmall : Tendsto (fun R => C*(2*(c R-a))) atTop (𝓝 0) := by
    have hh := (((hlimit.sub_const a).const_mul 2).const_mul C)
    simpa only [a,sub_self,mul_zero] using hh
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  obtain ⟨R,hR,hFee⟩ := (hUpper.and (hsmall.eventually_lt_const hε)).exists
  let Y := μ[F | outside R]
  letI : IsFiniteMeasure (μ.trim (hmeas R)) := isFiniteMeasure_trim (hmeas R)
  have hY : Integrable Y μ := integrable_condExp
  have hYmean : (∫ω,Y ω ∂μ)=a := integral_condExp (hmeas R)
  have hL1 := orderedPureDLR_l1_upper_envelope μ F Y hY (c R) hYmean hR
  filter_upwards [hRemote R] with j hj
  have hFW : Integrable (fun ω => F ω*W j ω) μ :=
    hF.mul_bdd (hW j) (by simpa only [Real.norm_eq_abs] using hWb j)
  have hYW : Integrable (fun ω => Y ω*W j ω) μ :=
    hY.mul_bdd (hW j) (by simpa only [Real.norm_eq_abs] using hWb j)
  have hW' : Integrable (W j) μ :=
    (integrable_const C).mono' (hW j) (by simpa only [Real.norm_eq_abs] using hWb j)
  have hPull := condExp_mul_of_aestronglyMeasurable_right (m:=outside R) hj hFW hF
  have hid : (∫ω,F ω*W j ω ∂μ)=(∫ω,Y ω*W j ω ∂μ) :=
    (integral_condExp (f:=fun ω => F ω*W j ω) (hmeas R)).symm.trans (integral_congr_ae hPull)
  have hDiff : (∫ω,Y ω*W j ω ∂μ)-a*w = ∫ω,(Y ω-a)*W j ω ∂μ := by
    simp only [sub_mul]
    rw [integral_sub hYW (hW'.const_mul a),integral_const_mul,hWt]
  have hProd : Integrable (fun ω => (Y ω-a)*W j ω) μ :=
    (hY.sub (integrable_const a)).mul_bdd (hW j) (by simpa only [Real.norm_eq_abs] using hWb j)
  have hDom : (∫ω, ‖(Y ω-a)*W j ω‖ ∂μ) ≤ C*(∫ω, |Y ω-a| ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hProd.norm (((hY.sub (integrable_const a)).abs).const_mul C)
    filter_upwards [hWb j] with ω hw
    rw [Real.norm_eq_abs, abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have hAbs : |∫ω, (Y ω-a)*W j ω ∂μ| ≤ ∫ω, ‖(Y ω-a)*W j ω‖ ∂μ := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ:=μ) (fun ω => (Y ω-a)*W j ω))
  rw [Real.dist_eq,hid,hDiff]
  exact (hAbs.trans (hDom.trans (mul_le_mul_of_nonneg_left hL1 hC))).trans_lt hFee

end TFIMCKG
