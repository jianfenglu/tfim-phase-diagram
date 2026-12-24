module
public import TFIMCKG.ExteriorTimeMultiplier

/-! The two horizontal contour bounds, with optional Gaussian
regularization, for the exact local time-shift multiplier. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem exterior_shift_denominator_horizontal (x σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
    Complex.exp (((x:ℂ)+(σ*(2*Real.pi):ℝ)*Complex.I)/2) =
      -(Real.exp (x/2):ℂ) := by
  rw [add_div,Complex.exp_add]
  have h1 : Complex.exp ((x:ℂ)/2)=(Real.exp (x/2):ℂ) := by norm_cast
  have h2 : Complex.exp (((σ*(2*Real.pi):ℝ):ℂ)*Complex.I/2)= -1 := by
    rcases hσ with (rfl|rfl)
    · rw [show (((1:ℝ)*(2*Real.pi):ℝ):ℂ)*Complex.I/2=(Real.pi:ℂ)*Complex.I by push_cast;ring,
        Complex.exp_pi_mul_I]
    · rw [show (((-1:ℝ)*(2*Real.pi):ℝ):ℂ)*Complex.I/2=-((Real.pi:ℂ)*Complex.I) by push_cast;ring,
        Complex.exp_neg_pi_mul_I]
  rw [h1,h2,mul_neg_one]

theorem exterior_shift_multiplier_horizontal (t x σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
    let z : ℂ := (x:ℂ)+(σ*(2*Real.pi):ℝ)*Complex.I
    ‖exteriorTimeMultiplier t z‖≤2*Real.exp (2*Real.pi*|t|) := by
  intro z
  have hσabs : |σ|=1 := by rcases hσ with (rfl|rfl) <;> norm_num
  have hzi : z.im=σ*(2*Real.pi) := by simp [z,Complex.mul_im]
  have hz : z≠0 := by
    intro h
    have h0 := congrArg Complex.im h
    rw [hzi,Complex.zero_im] at h0
    rcases hσ with (rfl|rfl) <;> nlinarith [Real.pi_pos]
  have hD : ‖1-Complex.exp (z/2)‖≥1 := by
    rw [exterior_shift_denominator_horizontal x σ hσ,sub_neg_eq_add,
      show (1:ℂ)+(Real.exp (x/2):ℂ)=((1+Real.exp (x/2):ℝ):ℂ) by push_cast;ring,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith only [Real.exp_nonneg (x/2)]
  have hA : (Complex.I*(t:ℂ)*z).re= -t*(σ*(2*Real.pi)) := by
    rw [mul_assoc,Complex.I_mul_re,Complex.mul_im,hzi]
    simp
  have hAr : -t*(σ*(2*Real.pi)) ≤2*Real.pi*|t| := by
    apply (le_abs_self _).trans_eq
    rw [abs_mul,abs_neg,abs_mul,hσabs,one_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    ring
  have hN : ‖Complex.exp (Complex.I*(t:ℂ)*z)-1‖≤2*Real.exp (2*Real.pi*|t|) := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_exp,hA,norm_one]
    have h₁ := Real.exp_le_exp.mpr hAr
    have h₂ : 1≤Real.exp (2*Real.pi*|t|) := Real.one_le_exp (by positivity)
    linarith
  rw [exterior_timeMultiplier_of_ne t hz,norm_div]
  have hd : 0<‖1-Complex.exp (z/2)‖ := zero_lt_one.trans_le hD
  apply (div_le_iff₀ hd).mpr
  exact hN.trans (le_mul_of_one_le_right (by positivity) hD)

theorem exterior_shift_gaussian_boundary (t x σ ε : ℝ) (hσ : σ=1 ∨ σ= -1)
    (hε : 0≤ε) (hε₁ : ε≤1) :
    let z : ℂ := (x:ℂ)+(σ*(2*Real.pi):ℝ)*Complex.I
    ‖exteriorTimeMultiplier t z * Complex.exp (-(ε:ℂ)*z^2)‖≤
      (2*Real.exp (2*Real.pi*|t|)*Real.exp ((2*Real.pi)^2))*Real.exp (-ε*x^2) := by
  intro z
  have hσsq : σ^2=1 := by rcases hσ with (rfl|rfl) <;> norm_num
  have hzi : z.im=σ*(2*Real.pi) := by simp [z,Complex.mul_im]
  have hzr : z.re=x := by simp [z,Complex.mul_re]
  have hd : (z*z).re=x^2-(2*Real.pi)^2 := by
    rw [Complex.mul_re,hzr,hzi,←pow_two,←pow_two,mul_pow,hσsq,one_mul]
  have h₁ : (-(ε:ℂ)*z^2).re= -ε*x^2+ε*(2*Real.pi)^2 := by
    rw [show -(ε:ℂ)*z^2=((-ε:ℝ):ℂ)*(z*z) by push_cast;ring,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hd]
    ring
  have h₂ : ε*(2*Real.pi)^2≤(2*Real.pi)^2 := by
    simpa using mul_le_mul_of_nonneg_right hε₁ (sq_nonneg (2*Real.pi))
  rw [norm_mul,Complex.norm_exp,h₁,Real.exp_add]
  calc
    _≤(2*Real.exp (2*Real.pi*|t|))*(Real.exp (-ε*x^2)*Real.exp ((2*Real.pi)^2)) :=
      mul_le_mul (exterior_shift_multiplier_horizontal t x σ hσ)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) (Real.exp_nonneg _))
        (by positivity) (by positivity)
    _=_ := by ring

end TFIMCKG
