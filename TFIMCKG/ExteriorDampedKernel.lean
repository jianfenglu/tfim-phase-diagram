module
public import TFIMCKG.ExteriorDampedContour
public import TFIMCKG.ExteriorPhysicalProposalTail
public import Mathlib.Analysis.Fourier.Inversion

/-! Integrable damped kernel, its exponentially weighted contour shifts,
and the exact Fourier inversion normalization used by the manuscript. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set Filter
open scoped FourierTransform

def exteriorDampedSymbol (t ε a x : ℝ) : ℂ :=
  exteriorDampedShiftIntegrand t 0 ε ((x:ℂ)+(a:ℂ)*Complex.I)

def exteriorDampedKernel (t ε a v : ℝ) : ℂ :=
  (2*Real.pi)⁻¹ • ∫ x : ℝ, exteriorDampedSymbol t ε a x * Complex.exp (Complex.I*(v:ℂ)*(x:ℂ))

theorem exteriorDampedSymbol_continuous (t ε a : ℝ) (ha : |a|<4*Real.pi) :
    Continuous (exteriorDampedSymbol t ε a) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx : |(((x:ℂ)+(a:ℂ)*Complex.I).im)|<4*Real.pi := by simpa [Complex.mul_im] using ha
  have h₁ : ContinuousAt (exteriorDampedShiftIntegrand t 0 ε) ((x:ℂ)+(a:ℂ)*Complex.I) :=
    (exterior_damped_shift_differentiable t 0 ε hx).continuousAt
  have h₂ : ContinuousAt (fun y : ℝ => (y:ℂ)+(a:ℂ)*Complex.I) x := by fun_prop
  exact h₁.tendsto.comp h₂.tendsto

theorem exterior_damped_kernel_shift (t ε a v : ℝ) (hε : 0<ε) (ha : |a|<4*Real.pi) :
    exteriorDampedKernel t ε 0 v=(Real.exp (-a*v):ℂ)*exteriorDampedKernel t ε a v := by
  have h (x : ℝ) :
      exteriorDampedShiftIntegrand t v ε ((x:ℂ)+(a:ℂ)*Complex.I) =
      (Real.exp (-a*v):ℂ) * (exteriorDampedSymbol t ε a x * Complex.exp (Complex.I*(v:ℂ)*(x:ℂ))) := by
    have hc : Complex.I*(v:ℂ)*((x:ℂ)+(a:ℂ)*Complex.I)=
        Complex.I*(v:ℂ)*(x:ℂ)+((-a*v:ℝ):ℂ) := by
      push_cast
      linear_combination (v:ℂ)*(a:ℂ)*Complex.I_mul_I
    unfold exteriorDampedSymbol exteriorDampedShiftIntegrand
    rw [hc,Complex.exp_add,←Complex.ofReal_exp]
    simp
    ring
  have h0 (x : ℝ) :
      exteriorDampedSymbol t ε 0 x * Complex.exp (Complex.I*(v:ℂ)*(x:ℂ)) =
      exteriorDampedShiftIntegrand t v ε x := by simp [exteriorDampedSymbol,exteriorDampedShiftIntegrand]
  simp only [exteriorDampedKernel,h0]
  rw [exterior_damped_real_to_horizontal t v ε a hε ha]
  simp_rw [h,integral_const_mul]
  rw [Complex.real_smul,Complex.real_smul]
  ring

theorem exterior_damped_kernel_bound (t ε a v : ℝ) :
    ‖exteriorDampedKernel t ε a v‖≤(2*Real.pi)⁻¹*(∫ x : ℝ,‖exteriorDampedSymbol t ε a x‖) := by
  rw [exteriorDampedKernel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with x
  have h : (Complex.I*(v:ℂ)*(x:ℂ)).re=0 := by
    rw [mul_assoc,Complex.I_mul_re,Complex.mul_im];simp
  rw [norm_mul,Complex.norm_exp,h,Real.exp_zero,mul_one]

theorem exterior_damped_kernel_continuous (t ε a : ℝ) (hε : 0<ε) (ha : |a|<4*Real.pi) :
    Continuous (exteriorDampedKernel t ε a) := by
  have hS := exteriorDampedSymbol_continuous t ε a ha
  have hSi : Integrable (exteriorDampedSymbol t ε a) :=
    exterior_damped_horizontal_integrable t 0 a ε ha hε
  have hInt : Continuous (fun v : ℝ => ∫ x : ℝ, exteriorDampedSymbol t ε a x *
      Complex.exp (Complex.I*(v:ℂ)*(x:ℂ))) := by
    apply continuous_of_dominated (bound:= fun x=>‖exteriorDampedSymbol t ε a x‖)
    · intro v
      exact (hS.mul (by fun_prop)).aestronglyMeasurable
    · intro v
      filter_upwards [] with x
      have h : (Complex.I*(v:ℂ)*(x:ℂ)).re=0 := by
        rw [mul_assoc,Complex.I_mul_re,Complex.mul_im];simp
      rw [norm_mul,Complex.norm_exp,h,Real.exp_zero,mul_one]
    · exact hSi.norm
    · exact ae_of_all _ fun x=>by fun_prop
  exact hInt.const_smul (2*Real.pi)⁻¹

theorem exterior_damped_kernel_exp_tail (t ε : ℝ) (hε : 0<ε) :
    ∃ B : ℝ, 0≤B ∧ ∀ v : ℝ,
      ‖exteriorDampedKernel t ε 0 v‖≤B*Real.exp (-(3*Real.pi)*|v|) := by
  let B (a : ℝ) := (2*Real.pi)⁻¹*(∫ x : ℝ,‖exteriorDampedSymbol t ε a x‖)
  have hB (a : ℝ) : 0≤B a := mul_nonneg (by positivity) (integral_nonneg fun _=>norm_nonneg _)
  refine ⟨max (B (3*Real.pi)) (B (-(3*Real.pi))), (hB _).trans (le_max_left _ _), ?_⟩
  intro v
  let a := if 0≤v then 3*Real.pi else -(3*Real.pi)
  have ha : |a|<4*Real.pi := by by_cases hv : 0≤v <;> simp [a,hv,abs_of_pos (by positivity : 0<3*Real.pi),Real.pi_pos] <;> norm_num
  have hav : -a*v=-(3*Real.pi)*|v| := by
    by_cases hv : 0≤v
    · simp [a,hv,abs_of_nonneg hv]
    · simp [a,hv,abs_of_nonpos (le_of_not_ge hv)]
  have hBa : B a≤max (B (3*Real.pi)) (B (-(3*Real.pi))) := by
    by_cases hv : 0≤v
    · simpa [a,hv] using le_max_left (B (3*Real.pi)) (B (-(3*Real.pi)))
    · simpa [a,hv] using le_max_right (B (3*Real.pi)) (B (-(3*Real.pi)))
  rw [exterior_damped_kernel_shift t ε a v hε ha,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),hav,mul_comm]
  exact mul_le_mul_of_nonneg_right ((exterior_damped_kernel_bound t ε a v).trans hBa) (Real.exp_nonneg _)

theorem exterior_damped_kernel_integrable (t ε a : ℝ) (hε : 0<ε)
    (ha : |a|≤2*Real.pi) : Integrable (exteriorDampedKernel t ε a) := by
  obtain ⟨B,hB,hK⟩ := exterior_damped_kernel_exp_tail t ε hε
  have hs : |a|<4*Real.pi := ha.trans_lt (by linarith [Real.pi_pos])
  apply ((exterior_integrable_exp_abs Real.pi_pos).const_mul B).mono'
    (exterior_damped_kernel_continuous t ε a hε hs).aestronglyMeasurable
  filter_upwards [] with v
  have he : exteriorDampedKernel t ε a v =
    (Real.exp (a*v):ℂ)* exteriorDampedKernel t ε 0 v := by
    rw [exterior_damped_kernel_shift t ε a v hε hs,←mul_assoc,←Complex.ofReal_mul,←Real.exp_add]
    have h : a*v+-a*v=0 := by ring
    rw [h,Real.exp_zero,Complex.ofReal_one,one_mul]
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (hK v) (Real.exp_nonneg _)).trans
  rw [←mul_assoc,mul_comm (Real.exp (a*v)) B,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hB
  have hv := mul_le_mul_of_nonneg_right ha (abs_nonneg v)
  rw [←abs_mul] at hv
  have hv' := (le_abs_self (a*v)).trans hv
  nlinarith only [hv']

end TFIMCKG
