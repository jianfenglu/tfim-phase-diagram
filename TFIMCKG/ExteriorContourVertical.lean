module
public import TFIMCKG.ExteriorRectangleShift

/-! Gaussian damping makes the vertical edges negligible by an elementary
reverse-triangle estimate; the assertion is uniform in the imaginary
part of the frequency inside each fixed-width rectangle. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set Filter
open scoped Topology Interval

theorem exterior_multiplier_vertical_norm (t : ℝ) (z : ℂ)
    (hx : 2≤|z.re|) :
    ‖exteriorTimeMultiplier t z‖≤4*Real.exp (|t| *|z.im|) := by
  have hz : z≠0 := by
    intro h
    rw [h,Complex.zero_re,abs_zero] at hx
    norm_num at hx
  have hd : (1/2:ℝ)≤‖1-Complex.exp (z/2)‖ := by
    have he : ‖Complex.exp (z/2)‖=Real.exp (z.re/2) := by rw [Complex.norm_exp,Complex.div_ofNat_re]
    have hsg : 2≤z.re ∨ z.re≤ -2 := by
      by_cases h : 0≤z.re
      · left; simpa [abs_of_nonneg h] using hx
      · right; rw [abs_of_nonpos (le_of_not_ge h)] at hx;linarith
    rcases hsg with hpos|hneg
    · have hlow : (2:ℝ)≤Real.exp (z.re/2) := by
        have h : (2:ℝ)≤Real.exp 1 := by have h := Real.add_one_le_exp (1:ℝ);norm_num at h;exact h
        exact h.trans (Real.exp_le_exp.mpr (by linarith))
      have hh := norm_sub_norm_le (Complex.exp (z/2)) (1:ℂ)
      rw [norm_one,he,norm_sub_rev] at hh
      linarith
    · have hlow : (2:ℝ)≤Real.exp 1 := by have h := Real.add_one_le_exp (1:ℝ);norm_num at h;exact h
      have hu : Real.exp (z.re/2)≤1/2 := calc
        _≤Real.exp (-(1:ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _≤_ := by rw [Real.exp_neg,one_div];exact (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ)<2)).mpr hlow
      have hh := norm_sub_norm_le (1:ℂ) (Complex.exp (z/2))
      rw [norm_one,he] at hh
      linarith
  have hn : ‖Complex.exp (Complex.I*(t:ℂ)*z)-1‖≤2*Real.exp (|t| *|z.im|) := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_exp,norm_one,mul_assoc,Complex.I_mul_re,Complex.mul_im]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    have he : -(t*z.im)≤|t| *|z.im| := by
      rw [←abs_mul, ←abs_neg (t*z.im)]
      exact le_abs_self _
    have he' := Real.exp_le_exp.mpr he
    have h1 : 1≤Real.exp (|t| * |z.im|) := Real.one_le_exp (mul_nonneg (abs_nonneg t) (abs_nonneg z.im))
    linarith
  rw [exterior_timeMultiplier_of_ne t hz,norm_div]
  have hd' : 0<‖1-Complex.exp (z/2)‖ := lt_of_lt_of_le (by norm_num) hd
  apply (div_le_iff₀ hd').mpr
  apply hn.trans
  have hh := mul_le_mul_of_nonneg_left hd (by positivity : 0≤4*Real.exp (|t| *|z.im|))
  nlinarith

def exteriorDampedShiftIntegrand (t v ε : ℝ) (z : ℂ) : ℂ :=
  exteriorTimeMultiplier t z * Complex.exp (-(ε:ℂ)*z^2) * Complex.exp (Complex.I*(v:ℂ)*z)

theorem exterior_damped_vertical_decay (t v ε : ℝ) (z : ℂ)
    (hε : 0≤ε) (hx : 2≤|z.re|) {a : ℝ} (ha : |z.im|≤|a|) :
    ‖exteriorDampedShiftIntegrand t v ε z‖≤
      (4*Real.exp ((|t|+|v|)*|a|+ε*|a|^2))*Real.exp (-ε*z.re^2) := by
  have hg : (-(ε:ℂ)*z^2).re= -ε*z.re^2+ε*z.im^2 := by
    rw [show -(ε:ℂ)*z^2=((-ε:ℝ):ℂ)*(z*z) by push_cast;ring,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.mul_re]
    ring
  have hv : (Complex.I*(v:ℂ)*z).re=-(v*z.im) := by
    rw [mul_assoc,Complex.I_mul_re,Complex.mul_im];simp
  have hz : -(v*z.im)≤|v| *|z.im| := by
    rw [←abs_mul,←abs_neg (v*z.im)]
    exact le_abs_self _
  rw [exteriorDampedShiftIntegrand,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,hg,hv]
  calc
    _≤4*Real.exp (|t| *|z.im|)*Real.exp (-ε*z.re^2+ε*z.im^2)*Real.exp (|v| *|z.im|) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (exterior_multiplier_vertical_norm t z hx) (Real.exp_nonneg _))
        (Real.exp_le_exp.mpr hz) (Real.exp_nonneg _) (by positivity)
    _=(4*Real.exp ((|t|+|v|)*|z.im|+ε*z.im^2))*Real.exp (-ε*z.re^2) := by
      simp only [mul_assoc,←Real.exp_add];congr 2;ring
    _≤_ := by
      have hh : z.im^2≤|a|^2 := by
        rw [←sq_abs z.im]
        exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      gcongr

end TFIMCKG
