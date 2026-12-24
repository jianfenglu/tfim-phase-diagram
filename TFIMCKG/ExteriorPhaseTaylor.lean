module
public import TFIMCKG.ExteriorModularMoment
public import TFIMCKG.GaussianCutHS
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A global quadratic Taylor remainder for imaginary phases, and its
weighted Hilbert–Schmidt summation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators MatrixOrder ComplexOrder

theorem modular_phase_remainder (x : ℝ) :
    ‖Complex.exp (Complex.I*(x:ℂ))-1-Complex.I*(x:ℂ)‖≤2*x^2 := by
  have hx' : ‖Complex.I*(x:ℂ)‖=|x| := by
    rw [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul]
  by_cases hx : |x|≤1
  · have ht := Complex.norm_exp_sub_one_sub_id_le (show ‖Complex.I*(x:ℂ)‖≤1 from hx' ▸ hx)
    rw [hx',sq_abs] at ht
    linarith only [ht,sq_nonneg x]
  · have hf := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x)
    rw [Real.norm_eq_abs] at hf
    have h := (norm_sub_le (Complex.exp (Complex.I*(x:ℂ))-1) (Complex.I*(x:ℂ))).trans (add_le_add hf hx'.le)
    have hs : |x|≤x^2 := by
      rw [←sq_abs]
      nlinarith only [mul_nonneg (abs_nonneg x) (show 0≤|x|-1 by linarith)]
    linarith only [h,hs]

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem cutHSNorm_unitary_conjugation (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    cutHSNorm ((U:Matrix n n ℂ)*A*(U:Matrix n n ℂ)ᴴ)=cutHSNorm A := by
  let V := (U:Matrix n n ℂ)
  have hv : Vᴴ*V=1 := Unitary.coe_star_mul_self U
  apply (sq_eq_sq₀ (cutHSNorm_nonneg _) (cutHSNorm_nonneg _)).mp
  simp only [cutHSNorm_sq]
  rw [←Complex.ofReal_re (gaussianHSNormSq _),←trace_conjTranspose_mul_eq_gaussianHSNormSq,
      ←Complex.ofReal_re (gaussianHSNormSq A),←trace_conjTranspose_mul_eq_gaussianHSNormSq]
  change ((V*A*Vᴴ)ᴴ*(V*A*Vᴴ)).trace.re=(Aᴴ*A).trace.re
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rw [show (V*(Aᴴ*Vᴴ))*(V*A*Vᴴ)=V*(Aᴴ*(Vᴴ*V)*A)*Vᴴ by noncomm_ring,hv,mul_one,Matrix.trace_mul_comm (V*(Aᴴ*A)),←mul_assoc,hv,one_mul]

theorem modular_diagonal_Taylor (w : n→ℝ) (hw : ∀j,0≤w j) (ω : n→n→ℝ)
    (B : Matrix n n ℂ) (t : ℝ) :
    cutHSNorm ((Matrix.of fun j k => (Complex.exp (Complex.I*((t*ω j k):ℂ))-1-Complex.I*((t*ω j k):ℂ)) * B j k) *
      Matrix.diagonal (fun k => (Real.sqrt (w k):ℂ)))^2 ≤
      4*t^4*∑j,∑k,w k*‖B j k‖^2*(ω j k)^4 := by
  rw [cutHSNorm_sq, gaussianHSNormSq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  simp only [Matrix.mul_diagonal,Matrix.of_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hw k)]
  have h := pow_le_pow_left₀ (norm_nonneg _) (modular_phase_remainder (t*ω j k)) 2
  push_cast at h
  calc
    _≤(2*(t*ω j k)^2)^2*‖B j k‖^2*w k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (hw k)
    _=_ := by ring

end TFIMCKG
