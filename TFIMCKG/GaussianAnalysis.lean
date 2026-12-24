module

public import TFIMCKG.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Tactic.Ring

/-! Scalar calculation of the Fourier Gaussian and its modular shift. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory

/-- Fourier transform of the Gaussian in the time-filter convention used by CKG. -/
theorem gaussian_fourier_integral (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (-((t : ℂ)^2) + Complex.I * (ω : ℂ) * (t : ℂ)) =
      (Real.sqrt Real.pi : ℂ) * (Real.exp (-(ω^2)/4) : ℂ) := by
  calc
    _ = (Real.pi : ℂ) ^ (1/2 : ℂ) *
        Complex.exp (((Complex.I * (ω : ℂ))^2) / 4) := by
      simpa [div_neg] using (integral_cexp_quadratic
        (b := (-1 : ℂ)) (by norm_num) (Complex.I * (ω : ℂ)) 0)
    _ = _ := by
      have hp : (Real.pi : ℂ) ^ (1/2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
        norm_num
      have hω : (Complex.I * (ω : ℂ))^2 = -((ω : ℂ)^2) := by
        rw [mul_pow, Complex.I_sq, neg_one_mul]
      rw [hp, hω, Complex.ofReal_exp]
      push_cast
      norm_num

/-- Bohr-frequency Gaussian shift used to express the parent gradient by
real-time filters rather than an imaginary-time norm estimate. -/
theorem gaussian_modular_shift (ω z : ℝ) :
    Real.exp (ω/2) * Real.exp (-((ω-z)^2)/4) =
      Real.exp (z/2+1/4) * Real.exp (-((ω-z-1)^2)/4) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end TFIMCKG
