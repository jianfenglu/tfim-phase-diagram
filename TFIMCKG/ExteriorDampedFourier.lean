module
public import TFIMCKG.ExteriorDampedKernel
public import Mathlib.Analysis.Fourier.Convolution

/-! Fourier inversion of the actual CKG contour kernel, with the (2\pi)
conversion from Bohr angular frequencies to the unitary Fourier convention. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped FourierTransform

def exteriorDampedCycles (t ε a ξ : ℝ) : ℂ :=
  exteriorDampedSymbol t ε a (2*Real.pi*ξ)

theorem exterior_damped_cycles_integrable (t ε a : ℝ) (hε : 0<ε)
    (ha : |a|<4*Real.pi) : Integrable (exteriorDampedCycles t ε a) := by
  have h : Integrable (exteriorDampedSymbol t ε a) :=
    exterior_damped_horizontal_integrable t 0 a ε ha hε
  exact h.comp_mul_left' (by positivity : 0<2*Real.pi).ne'

theorem exterior_damped_cycles_inverse (t ε a : ℝ) :
    𝓕⁻ (exteriorDampedCycles t ε a) = exteriorDampedKernel t ε a := by
  funext v
  rw [Real.fourierInv_eq',exteriorDampedKernel]
  let j (x : ℝ) := exteriorDampedSymbol t ε a x * Complex.exp (Complex.I*(v:ℂ)*(x:ℂ))
  have heq (ξ : ℝ) : Complex.exp (↑(2*Real.pi*@inner ℝ ℝ _ ξ v)*Complex.I) •
        exteriorDampedCycles t ε a ξ = j (2*Real.pi*ξ) := by
    simp only [exteriorDampedCycles,j,Real.inner_apply,smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  simp_rw [heq]
  rw [Measure.integral_comp_mul_left j,abs_of_nonneg (by positivity)]

theorem exterior_damped_kernel_fourier (t ε a : ℝ) (hε : 0<ε)
    (ha : |a|≤2*Real.pi) : 𝓕 (exteriorDampedKernel t ε a)=exteriorDampedCycles t ε a := by
  have hs : |a|<4*Real.pi := ha.trans_lt (by linarith [Real.pi_pos])
  have hC : Continuous (exteriorDampedCycles t ε a) :=
    (exteriorDampedSymbol_continuous t ε a hs).comp (by fun_prop)
  have hK := exterior_damped_kernel_integrable t ε a hε ha
  have hF : Integrable (𝓕 (exteriorDampedCycles t ε a)) := by
    have hf : (𝓕 (exteriorDampedCycles t ε a)) = fun x : ℝ => exteriorDampedKernel t ε a (-x) := by
      funext x
      rw [←exterior_damped_cycles_inverse,Real.fourierInv_eq_fourier_neg,neg_neg]
    rw [hf]
    simpa using hK.comp_mul_left' (by norm_num : (-1:ℝ)≠0)
  rw [←exterior_damped_cycles_inverse]
  exact hC.fourier_fourierInv_eq (exterior_damped_cycles_integrable t ε a hε hs) hF

end TFIMCKG
