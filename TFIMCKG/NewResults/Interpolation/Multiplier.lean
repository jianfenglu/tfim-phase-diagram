module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scalar multiplier for short-root interpolation

The upper edge of the strip in Appendix L.2.2 (p. 156, lines 5781–5784) uses
`shortRootMultiplier t x` at a real frequency shifted by a log-eigenvalue ratio.
The real logistic function there is `Real.sigmoid (x / 2)`.
-/

@[expose] public noncomputable section

namespace TFIMCKG

open Complex

/-- The scalar multiplier `g_t(x)`, including its value at zero frequency. -/
def shortRootMultiplier (t x : ℝ) : ℂ :=
  if x = 0 then 1 + 2 * I * t
  else (1 - exp (-(1 / 2 + I * t) * x)) / (1 - (Real.exp (-(x / 2)) : ℂ))

/-- The hyperbolic-sine term of the decomposition, extended at zero. -/
def shortRootSinhTerm (t x : ℝ) : ℂ :=
  if x = 0 then 2 * I * t
  else (1 - exp (-I * t * x)) / (Real.sinh (x / 2) : ℂ)

@[simp] theorem shortRootMultiplier_zero (t : ℝ) :
    shortRootMultiplier t 0 = 1 + 2 * I * t := ite_eq_left rfl

@[simp] theorem shortRootSinhTerm_zero (t : ℝ) :
    shortRootSinhTerm t 0 = 2 * I * t := ite_eq_left rfl

theorem shortRootMultiplier_of_ne_zero (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    shortRootMultiplier t x =
      (1 - exp (-(1 / 2 + I * t) * x)) / (1 - (Real.exp (-(x / 2)) : ℂ)) := ite_eq_right hx

theorem shortRootSinhTerm_of_ne_zero (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    shortRootSinhTerm t x =
      (1 - exp (-I * t * x)) / (Real.sinh (x / 2) : ℂ) := ite_eq_right hx

theorem shortRootMultiplier_denom_ne_zero {x : ℝ} (hx : x ≠ 0) :
    1 - (Real.exp (-(x / 2)) : ℂ) ≠ 0 := by
  rw [sub_ne_zero, ne_comm, Ne, ofReal_eq_one]
  exact mt (Real.exp_eq_one_iff _).mp (neg_ne_zero.mpr (div_ne_zero hx two_ne_zero))

/-- Clearing the exponential denominator is valid even for colliding frequencies. -/
theorem shortRootMultiplier_mul_one_sub_exp (t x : ℝ) :
    shortRootMultiplier t x * (1 - (Real.exp (-(x / 2)) : ℂ)) =
      1 - exp (-(1 / 2 + I * t) * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [shortRootMultiplier_of_ne_zero t hx, div_mul_cancel₀ _ (shortRootMultiplier_denom_ne_zero hx)]

private theorem split_fraction {q : ℂ} (z : ℂ) (hq : q ≠ 0)
    (h₁ : 1 - q ≠ 0) (h₂ : 1 + q ≠ 0) :
    (1 - q * z) / (1 - q) = (1 + q)⁻¹ + z * ((1 + q)⁻¹ * q) +
      (1 - z) / ((q⁻¹ - q) / 2) := by
  rw [show (q⁻¹ - q) / 2 = (1 - q) * (1 + q) / (2 * q) by field_simp; ring]
  field_simp
  ring

/-- The two real logistic weights and the remaining hyperbolic term of L.2.2. -/
theorem shortRootMultiplier_decomposition (t x : ℝ) :
    shortRootMultiplier t x = (Real.sigmoid (x / 2) : ℂ) +
      exp (-I * t * x) * (Real.sigmoid (-(x / 2)) : ℂ) + shortRootSinhTerm t x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [shortRootMultiplier_zero, shortRootSinhTerm_zero, zero_div, neg_zero,
      Real.sigmoid_zero, ofReal_inv, ofReal_ofNat, ofReal_zero, mul_zero, exp_zero]
    ring
  have hphase : exp (-(1 / 2 + I * t) * x) =
      (Real.exp (-(x / 2)) : ℂ) * exp (-I * t * x) := by
    rw [ofReal_exp, ofReal_neg, ofReal_div, ofReal_ofNat, ← exp_add]
    congr 1
    ring
  have hinv : Real.exp (x / 2) = (Real.exp (-(x / 2)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [shortRootMultiplier_of_ne_zero t hx, shortRootSinhTerm_of_ne_zero t hx,
    hphase, ← Real.sigmoid_mul_rexp_neg, Real.sigmoid_def, Real.sinh_eq, hinv]
  simp only [ofReal_div, ofReal_ofNat, ofReal_sub, ofReal_inv, ofReal_mul,
    ofReal_add, ofReal_one]
  apply split_fraction _ (ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (shortRootMultiplier_denom_ne_zero hx)
  rw [← ofReal_one, ← ofReal_add, ofReal_ne_zero]
  positivity

private theorem dslope_sinh_ne_zero (y : ℝ) : dslope Real.sinh 0 y ≠ 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [dslope_same, Real.deriv_sinh, Real.cosh_zero]
    exact one_ne_zero
  rw [dslope_of_ne _ hy, slope_def_field, Real.sinh_zero, sub_zero, sub_zero]
  exact div_ne_zero (Real.sinh_ne_zero.mpr hy) hy

/-- Express both differences using their continuous divided differences.
This also covers `t = 0`, when the exponential has zero argument for all `x`. -/
private theorem shortRootSinhTerm_eq_dslope (t x : ℝ) :
    shortRootSinhTerm t x = 2 * I * t * dslope exp 0 (-I * t * x) /
      ofReal (dslope Real.sinh 0 (x / 2)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Complex.deriv_exp, Real.deriv_sinh]
  have hx' := div_ne_zero hx (two_ne_zero : (2 : ℝ) ≠ 0)
  have h := sub_smul_dslope exp 0 (-I * t * x)
  rw [sub_zero, smul_eq_mul, exp_zero] at h
  rw [shortRootSinhTerm_of_ne_zero t hx, ← neg_sub, ← h, dslope_of_ne _ hx',
    slope_def_field, Real.sinh_zero, sub_zero, sub_zero, ofReal_div, ofReal_div, ofReal_ofNat]
  rw [div_div_eq_mul_div]
  ring

/-- Continuity of the hyperbolic term jointly in time and frequency. -/
theorem continuous_shortRootSinhTerm :
    Continuous (fun p : ℝ × ℝ => shortRootSinhTerm p.1 p.2) := by
  have he : Continuous (dslope exp 0) :=
    continuousOn_univ.mp ((continuousOn_dslope Filter.univ_mem).mpr
      ⟨continuous_exp.continuousOn, differentiable_exp 0⟩)
  have hs : Continuous (dslope Real.sinh 0) :=
    continuousOn_univ.mp ((continuousOn_dslope Filter.univ_mem).mpr
      ⟨Real.continuous_sinh.continuousOn, Real.differentiable_sinh 0⟩)
  simp_rw [shortRootSinhTerm_eq_dslope]
  exact Continuous.div (by fun_prop) (by fun_prop)
    (fun _ => ofReal_ne_zero.mpr (dslope_sinh_ne_zero _))

/-- Joint continuity of the multiplier, including at `x = 0`. -/
theorem continuous_shortRootMultiplier :
    Continuous (fun p : ℝ × ℝ => shortRootMultiplier p.1 p.2) := by
  simp_rw [shortRootMultiplier_decomposition]
  exact Continuous.add (by fun_prop) continuous_shortRootSinhTerm

private theorem shortRoot_phase_eq (t x : ℝ) :
    -I * t * x = I * ((-t * x : ℝ) : ℂ) := by
  rw [ofReal_mul, ofReal_neg]
  ring

/-- The phase difference cancels the small denominator uniformly in frequency. -/
theorem norm_shortRootSinhTerm_le (t x : ℝ) : ‖shortRootSinhTerm t x‖ ≤ 2 * |t| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.norm_eq_abs]
  have hs := Real.sinh_ne_zero.mpr (div_ne_zero hx (two_ne_zero : (2 : ℝ) ≠ 0))
  rw [shortRootSinhTerm_of_ne_zero t hx, norm_div, norm_real, Real.norm_eq_abs,
    div_le_iff₀ (abs_pos.mpr hs), Real.abs_sinh]
  calc
    ‖1 - exp (-I * t * x)‖ ≤ |t| * |x| := by
      rw [norm_sub_rev, shortRoot_phase_eq]
      simpa only [Real.norm_eq_abs, abs_mul, abs_neg] using
        Real.norm_exp_I_mul_ofReal_sub_one_le (x := -t * x)
    _ = 2 * |t| * |x / 2| := by rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; ring
    _ ≤ 2 * |t| * Real.sinh |x / 2| :=
      mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr (abs_nonneg _)) (by positivity)

/-- The logistic weights sum to one, giving a uniform bound linear in `|t|`. -/
theorem norm_shortRootMultiplier_le (t x : ℝ) : ‖shortRootMultiplier t x‖ ≤ 1 + 2 * |t| := by
  rw [shortRootMultiplier_decomposition]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_shortRootSinhTerm_le t x))
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_of_nonneg (Real.sigmoid_nonneg _),
    Complex.norm_of_nonneg (Real.sigmoid_nonneg _), shortRoot_phase_eq,
    norm_exp_I_mul_ofReal, one_mul, Real.sigmoid_neg, add_sub_cancel]

end TFIMCKG
