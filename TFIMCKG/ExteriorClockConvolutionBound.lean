module
public import TFIMCKG.ExteriorClockPlancherel
public import TFIMCKG.ExteriorTimeMultiplierBoundary

/-! The bounded physical Fourier symbol controls convolution on the
full real line after exponential tilting. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped FourierTransform Convolution ENNReal

theorem exterior_clock_bounded_integrable_memLp (f : ℝ→ℂ) (hf : Integrable f)
    (M : ℝ) (hM : ∀x,‖f x‖≤M) : MemLp f 2 volume := by
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable (p:=2) (by norm_num) (by norm_num)).mp
  apply (hf.norm.const_mul M).mono'
  · simp only [ENNReal.toReal_ofNat,Real.rpow_two,pow_two]
    exact hf.aestronglyMeasurable.norm.mul hf.aestronglyMeasurable.norm
  · filter_upwards [] with x
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _)]
    simpa [pow_two,mul_comm] using mul_le_mul_of_nonneg_left (hM x) (norm_nonneg (f x))

theorem exterior_clock_convolution_bound (k f : ℝ→ℂ) (hk : Integrable k)
    (hfm : StronglyMeasurable f) (hf : Integrable f) (hf₂ : MemLp f 2 volume) (M C : ℝ)
    (hM : 0≤M) (hC : 0≤C) (hfB : ∀x,‖f x‖≤M) (hkB : ∀x,‖𝓕 k x‖≤C) :
    MemLp (exteriorClockConvolution k f) 2 volume ∧
    eLpNorm (exteriorClockConvolution k f) 2 volume ≤ ENNReal.ofReal C*eLpNorm f 2 volume := by
  have hc : exteriorClockConvolution k f = k ⋆[ContinuousLinearMap.mul ℂ ℂ] f := rfl
  have hki : Integrable (exteriorClockConvolution k f) := hc ▸ hk.integrable_convolution _ hf
  have hB (x : ℝ) : ‖exteriorClockConvolution k f x‖ ≤ (∫ y : ℝ, ‖k y‖)*M := by
    apply (norm_integral_le_integral_norm _).trans
    rw [←integral_mul_const]
    apply integral_mono_ae
    · have hfx : StronglyMeasurable (fun y : ℝ=> f (x-y)) :=
        hfm.comp_measurable (by fun_prop)
      apply (hk.norm.mul_const M).mono' (hk.aestronglyMeasurable.mul hfx.aestronglyMeasurable).norm
      filter_upwards [] with y
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      change ‖k y * f (x-y)‖ ≤ ‖k y‖ * M
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hfB (x-y)) (norm_nonneg _)
    · exact hk.norm.mul_const _
    · filter_upwards [] with y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hfB (x-y)) (norm_nonneg _)
  have h₂ := exterior_clock_bounded_integrable_memLp _ hki _ hB
  refine ⟨h₂,?_⟩
  obtain ⟨hFL,hFN⟩ := exterior_clock_fourier_memLp _ hki h₂
  obtain ⟨hFl,hFn⟩ := exterior_clock_fourier_memLp _ hf hf₂
  rw [←hFN,←hFn,←Real.enorm_of_nonneg hC,←eLpNorm_const_smul]
  apply eLpNorm_mono hFL.aestronglyMeasurable
  intro x
  rw [hc,Real.fourier_mul_convolution_eq hk hf,norm_mul,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hkB x) (norm_nonneg _)

theorem exterior_damped_clock_convolution_bound (t ε σ : ℝ) (hε : 0<ε) (hε₁ : ε≤1)
    (hσ : σ=1 ∨ σ= -1) (f : ℝ→ℂ) (hfm : StronglyMeasurable f) (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (M : ℝ) (hM : 0≤M) (hfB : ∀x,‖f x‖≤M) :
    let a := σ*(2*Real.pi)
    let C := 2*Real.exp (2*Real.pi*|t|)*Real.exp ((2*Real.pi)^2)
    MemLp (exteriorClockConvolution (exteriorDampedKernel t ε a) f) 2 volume ∧
      eLpNorm (exteriorClockConvolution (exteriorDampedKernel t ε a) f) 2 volume ≤
        ENNReal.ofReal C*eLpNorm f 2 volume := by
  intro a C
  have ha : |a|≤2*Real.pi := by
    rcases hσ with (rfl|rfl) <;> simp [a,abs_of_pos (by positivity : 0<2*Real.pi)]
  apply exterior_clock_convolution_bound _ _ (exterior_damped_kernel_integrable t ε a hε ha) hfm hf hf₂
    M C hM (by dsimp [C];positivity) hfB
  rw [exterior_damped_kernel_fourier t ε a hε ha]
  intro x
  have H := exterior_shift_gaussian_boundary t (2*Real.pi*x) σ ε hσ hε.le hε₁
  have he : Real.exp (-ε*(2*Real.pi*x)^2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hε.le (sq_nonneg (2*Real.pi*x))])
  simpa [a,C,exteriorDampedCycles,exteriorDampedSymbol,exteriorDampedShiftIntegrand] using
    H.trans (mul_le_of_le_one_right (by dsimp [C];positivity : 0≤C) he)

end TFIMCKG
