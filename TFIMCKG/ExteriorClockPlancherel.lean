module
public import TFIMCKG.ExteriorDampedModes
public import Mathlib.Analysis.Fourier.LpSpace

/-! Compatibility of the integral Fourier transform with the unitary
Fourier transform on (L^1\cap L^2), allowing nonsmooth clock annuli. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped FourierTransform ENNReal SchwartzMap

theorem exterior_clock_fourier_ae (f : ℝ→ℂ) (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    ((𝓕 (hf₂.toLp f) : Lp ℂ 2 volume) : ℝ→ℂ) =ᵐ[volume] (𝓕 f) := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · have hC : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
    exact hC.locallyIntegrable
  intro g hg hgs
  have hgc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgs.comp_left rfl
  have hgd : ContDiff ℝ _ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  let G := hgc.toSchwartzMap hgd
  have hG (x : ℝ) : G x • f x = g x • f x := by simp [G,Complex.real_smul]
  have hL (x : ℝ) : G x • (𝓕 (hf₂.toLp f) : Lp ℂ 2 volume) x =
      g x • (𝓕 (hf₂.toLp f) : Lp ℂ 2 volume) x := by simp [G,Complex.real_smul]
  have hF (x : ℝ) : G x • (𝓕 f) x = g x • (𝓕 f) x := by simp [G,Complex.real_smul]
  simp_rw [←hL,←hF]
  rw [←Lp.toTemperedDistribution_apply,←Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply]
  trans ∫ x : ℝ, (𝓕 G) x • f x
  · apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp] with x hx
    exact congrArg (fun a : ℂ => (𝓕 G) x • a) hx
  have hh := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner G.integrable hf
  have hFlip : (innerₗ ℝ).flip = innerₗ ℝ := by ext; rfl
  rw [hFlip] at hh
  have hGf (x : ℝ) : (𝓕 G) x = 𝓕 (G : ℝ→ℂ) x := congrFun (SchwartzMap.fourier_coe G) x
  simp_rw [hGf]
  simpa [Real.fourier_eq,smul_eq_mul,VectorFourier.fourierIntegral] using hh

theorem exterior_clock_fourier_memLp (f : ℝ→ℂ) (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume ∧ eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  have ha := exterior_clock_fourier_ae f hf hf₂
  have hLp := Lp.memLp (𝓕 (hf₂.toLp f) : Lp ℂ 2 volume)
  refine ⟨hLp.ae_eq ha, ?_⟩
  rw [←eLpNorm_congr_ae ha]
  rw [←Lp.enorm_def,←Lp.enorm_toLp hf₂]
  rw [enorm_eq_nnnorm,enorm_eq_nnnorm]
  exact congrArg ((↑) : NNReal → ENNReal) (NNReal.eq (Lp.norm_fourier_eq (hf₂.toLp f)))

end TFIMCKG
