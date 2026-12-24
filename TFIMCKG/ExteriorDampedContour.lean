module
public import TFIMCKG.ExteriorContourVertical
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Actual Gaussian-damped scalar contour shift for the regularized
Fourier kernel in the time multiplier argument. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set Filter
open scoped Topology Interval

theorem exterior_damped_shift_differentiable (t v ε : ℝ) {z : ℂ}
    (hstrip : |z.im|<4*Real.pi) :
    DifferentiableAt ℂ (exteriorDampedShiftIntegrand t v ε) z := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ=>Complex.exp (-(ε:ℂ)*z^2)) z := by fun_prop
  have h2 : DifferentiableAt ℂ (fun z : ℂ=>Complex.exp (Complex.I*(v:ℂ)*z)) z := by fun_prop
  exact ((exterior_timeMultiplier_differentiable t hstrip).mul h1).mul h2

theorem exterior_damped_horizontal_integrable (t v a ε : ℝ)
    (ha : |a|<4*Real.pi) (hε : 0<ε) :
    Integrable (fun x : ℝ=>exteriorDampedShiftIntegrand t v ε ((x:ℂ)+(a:ℂ)*Complex.I)) := by
  let f (x : ℝ) := exteriorDampedShiftIntegrand t v ε ((x:ℂ)+(a:ℂ)*Complex.I)
  let C := 4*Real.exp ((|t|+|v|)*|a|+ε*|a|^2)
  have hF : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hZ : |(((x:ℂ)+(a:ℂ)*Complex.I).im)|<4*Real.pi := by simpa [Complex.mul_im] using ha
    have hA : Continuous (fun x : ℝ => (x:ℂ)+(a:ℂ)*Complex.I) := by fun_prop
    have hB : ContinuousAt (exteriorDampedShiftIntegrand t v ε) ((x:ℂ)+(a:ℂ)*Complex.I) :=
      (exterior_damped_shift_differentiable t v ε hZ).continuousAt
    have hAx : ContinuousAt (fun x : ℝ => (x:ℂ)+(a:ℂ)*Complex.I) x := hA.continuousAt
    exact hB.tendsto.comp hAx.tendsto
  have hG : Integrable (fun x : ℝ=>C*Real.exp (-ε*x^2)) :=
    (integrable_exp_neg_mul_sq hε).const_mul _
  have H₁ : IntegrableOn f (Icc (-2) (2:ℝ)) := hF.continuousOn.integrableOn_compact isCompact_Icc
  have H₂ : IntegrableOn f (Icc (-2) (2:ℝ))ᶜ := hG.integrableOn.mono' hF.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc.compl] with x hx
      have hX : (2:ℝ)≤|x| := by
        by_contra h
        exact hx (abs_le.mp (le_of_lt (lt_of_not_ge h)))
      have H := exterior_damped_vertical_decay t v ε ((x:ℂ)+(a:ℂ)*Complex.I) hε.le
        (by simpa [Complex.mul_re] using hX) (by simp [Complex.mul_im] : |(((x:ℂ)+(a:ℂ)*Complex.I).im)|≤|a|)
      simpa [f,C,Complex.mul_re] using H)
  have hh := H₁.union H₂
  rwa [union_compl_self,integrableOn_univ] at hh

theorem exterior_damped_vertical_vanish (t v ε a σ : ℝ)
    (hε : 0<ε) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun R : ℝ => ∫ y in (0:ℝ)..a,
      exteriorDampedShiftIntegrand t v ε (((σ*R:ℝ):ℂ)+(y:ℂ)*Complex.I)) atTop (𝓝 0) := by
  let C := 4*Real.exp ((|t|+|v|)*|a|+ε*|a|^2)
  have hsq : Tendsto (fun R : ℝ=>R^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hterm : Tendsto (fun R : ℝ => -ε*R^2) atTop atBot :=
    tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hε) hsq
  have hlim := (Real.tendsto_exp_atBot.comp hterm).const_mul (C*|a|)
  simp only [mul_zero] at hlim
  apply squeeze_zero_norm' (a:=fun R : ℝ=>(C*|a|)*Real.exp (-ε*R^2)) ?_ hlim
  filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
  have h₀ : ∀ y∈uIoc 0 a, |y|≤|a| := by
    intro y hy
    rcases Set.mem_uIoc.mp hy with ⟨hb,ht⟩|⟨hb,ht⟩
    · exact (abs_of_nonneg hb.le).trans_le (ht.trans (le_abs_self a))
    · rw [abs_of_nonpos ht,abs_of_nonpos (hb.le.trans ht)]
      exact neg_le_neg hb.le
  have hC : ∀ y∈uIoc 0 a,
      ‖exteriorDampedShiftIntegrand t v ε (((σ*R:ℝ):ℂ)+(y:ℂ)*Complex.I)‖≤C*Real.exp (-ε*R^2) := by
    intro y hy
    have hR₀ : 2≤|σ*R| := by rcases hσ with (rfl|rfl) <;> simpa [abs_of_nonneg (by linarith : 0≤R)]
    have hσ₂ : σ^2=1 := by rcases hσ with (rfl|rfl) <;> norm_num
    have H := exterior_damped_vertical_decay t v ε (((σ*R:ℝ):ℂ)+(y:ℂ)*Complex.I) hε.le
      (by simpa [Complex.mul_re] using hR₀) (by simpa [Complex.mul_im] using h₀ y hy)
    simpa [C,Complex.mul_re,mul_pow,hσ₂] using H
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hC).trans_eq (by ring_nf)

theorem exterior_damped_real_to_horizontal (t v ε a : ℝ)
    (hε : 0<ε) (ha : |a|<4*Real.pi) :
    (∫ x : ℝ,exteriorDampedShiftIntegrand t v ε x)=
      ∫ x : ℝ,exteriorDampedShiftIntegrand t v ε ((x:ℂ)+(a:ℂ)*Complex.I) := by
  have h1 := exterior_damped_horizontal_integrable t v 0 ε (by simpa using (by positivity : (0:ℝ)<4*Real.pi)) hε
  have h2 := exterior_damped_horizontal_integrable t v a ε ha hε
  apply exterior_rectangle_shift_of_edges _ _
    (fun z hz=>exterior_damped_shift_differentiable t v ε (hz.trans_lt ha))
    (by simpa using h1) h2
  · simpa using exterior_damped_vertical_vanish t v ε a 1 hε (Or.inl rfl)
  · simpa using exterior_damped_vertical_vanish t v ε a (-1) hε (Or.inr rfl)

end TFIMCKG
