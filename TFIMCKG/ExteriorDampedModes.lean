module
public import TFIMCKG.ExteriorDampedFourier

/-! Actual damped kernel on each Bohr frequency, and exponential tilting
of the time convolution at any height allowed by the integrable strip. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped FourierTransform

def exteriorClockConvolution (k f : ℝ→ℂ) (v : ℝ) : ℂ := ∫ y : ℝ, k y * f (v-y)

def exteriorClockMode (ω v : ℝ) : ℂ := Complex.exp (Complex.I*(v:ℂ)*(ω:ℂ))

theorem exterior_damped_kernel_action_mode (t ε ω v : ℝ) (hε : 0<ε) :
    exteriorClockConvolution (exteriorDampedKernel t ε 0) (exteriorClockMode ω) v =
      exteriorDampedSymbol t ε 0 ω * exteriorClockMode ω v := by
  have h (y : ℝ) : exteriorClockMode ω (v-y)=
      exteriorClockMode ω v*Complex.exp (-(Complex.I*(y:ℂ)*(ω:ℂ))) := by
    unfold exteriorClockMode
    rw [show Complex.I * ((v - y : ℝ):ℂ) * (ω:ℂ)=
      Complex.I*(v:ℂ)*(ω:ℂ)+ -(Complex.I*(y:ℂ)*(ω:ℂ)) by push_cast;ring,
      Complex.exp_add]
  unfold exteriorClockConvolution
  simp_rw [h,mul_left_comm (exteriorDampedKernel t ε 0 _) (exteriorClockMode ω v),integral_const_mul]
  have hc : (2*Real.pi)*(ω/(2*Real.pi))=ω := by
    field_simp [Real.pi_ne_zero]
  have hF := congrFun (exterior_damped_kernel_fourier t ε 0 hε (by simp [Real.pi_pos.le])) (ω/(2*Real.pi))
  rw [Real.fourier_eq',exteriorDampedCycles,hc] at hF
  have hI :
      (∫ y : ℝ, exteriorDampedKernel t ε 0 y * Complex.exp (-(Complex.I*(y:ℂ)*(ω:ℂ)))) =
      exteriorDampedSymbol t ε 0 ω := by
    rw [←hF]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [smul_eq_mul,mul_comm]
    congr 2
    rw [Real.inner_apply]
    push_cast
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [hI,mul_comm]

theorem exterior_damped_kernel_tilted (t ε a v : ℝ) (hε : 0<ε) (ha : |a|≤2*Real.pi) :
    exteriorDampedKernel t ε a v =
      (Real.exp (a*v):ℂ) * exteriorDampedKernel t ε 0 v := by
  have hs : |a|<4*Real.pi := ha.trans_lt (by linarith [Real.pi_pos])
  rw [exterior_damped_kernel_shift t ε a v hε hs,←mul_assoc,←Complex.ofReal_mul,←Real.exp_add]
  have h : a*v+-a*v=0 := by ring
  rw [h,Real.exp_zero,Complex.ofReal_one,one_mul]

theorem exterior_damped_convolution_tilted (t ε a v : ℝ) (hε : 0<ε)
    (ha : |a|≤2*Real.pi) (f : ℝ→ℂ) :
    exteriorClockConvolution (exteriorDampedKernel t ε a)
      (fun y => (Real.exp (a*y):ℂ)*f y) v =
    (Real.exp (a*v):ℂ) * exteriorClockConvolution (exteriorDampedKernel t ε 0) f v := by
  unfold exteriorClockConvolution
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [exterior_damped_kernel_tilted t ε a y hε ha]
  calc
    _ = ((Real.exp (a*y):ℂ)*(Real.exp (a*(v-y)):ℂ))*(exteriorDampedKernel t ε 0 y*f (v-y)) := by ring
    _ = _ := by rw [←Complex.ofReal_mul,←Real.exp_add,show a*y+a*(v-y)=a*v by ring]

end TFIMCKG
