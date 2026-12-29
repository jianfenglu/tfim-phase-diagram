module
public import TFIMCKG.Unconditional.Gross.Strip
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite-dimensional weighted two-to-four estimate implies a Gross
inequality. Only diagonal matrix elements in the trial operator's eigenbasis
are needed. Zero eigenvalues are allowed throughout. -/

public section
namespace TFIMCKG.Gross
open scoped BigOperators
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem exp_weight {d : ℝ} (hd : 0 < d) (x : ℝ) :
    |x| * Real.exp ((Real.log (x^2) + Real.log d) / 4) =
      |x| * Real.sqrt (|x| * Real.sqrt d) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [show (Real.log (x^2) + Real.log d) / 4 =
      ((Real.log (x^2) + Real.log d) / 2) / 2 by ring,
    Real.exp_half, Real.exp_half, Real.exp_add, Real.exp_log (sq_pos_of_ne_zero hx),
    Real.exp_log hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private theorem cs_unit (r f : ι → ℝ) (hr : ∑ i, r i^2 = 1)
    (hf : ∑ i, f i^2 ≤ 1) : ∑ i, r i * f i ≤ 1 := by
  apply (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
  rw [hr, Real.sqrt_one, one_mul]
  exact (Real.sqrt_le_sqrt hf).trans_eq Real.sqrt_one

private theorem right_bound {d : ℝ} (hd : 0 < d) (r : ι → ℝ) (f : ι → ℂ)
    (hr : ∑ i, r i^2 = 1) (hf : ∑ i, ‖f i‖^4 ≤ d⁻¹) :
    ∑ i, |r i| * Real.exp ((Real.log (r i ^ 2) + Real.log d) / 4) * ‖f i‖ ≤ 1 := by
  have h : ∑ i, |r i|^2 = 1 := by simp only [sq_abs, hr]
  simp only [exp_weight hd, mul_assoc]
  refine cs_unit _ _ h ?_
  have h2 : ∑ i, (Real.sqrt d * ‖f i‖^2)^2 ≤ 1 := by
    simp only [mul_pow, Real.sq_sqrt hd.le, ← pow_mul, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hf hd.le).trans_eq (mul_inv_cancel₀ hd.ne')
  simpa only [mul_pow, Real.sq_sqrt (show 0 ≤ |r _| * Real.sqrt d by positivity),
    mul_assoc] using cs_unit _ _ h h2

private theorem weighted_norm_bound {d : ℝ} (hd : 0 < d)
    (r : ι → ℝ) (hr : ∑ i, r i^2 = 1)
    (f : ι → ℂ) (z : ℂ) (hz : z.re = 0 ∨ z.re = 1)
    (hl : z.re = 0 → ∑ i, ‖f i‖^2 ≤ 1)
    (hh : z.re = 1 → ∑ i, ‖f i‖^4 ≤ d⁻¹) :
    ‖∑ i, (r i : ℂ) *
      Complex.exp (z * (((Real.log (r i ^ 2) + Real.log d) / 4 : ℝ) : ℂ)) * f i‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rcases hz with h0 | h1
  · simp only [h0, zero_mul, Real.exp_zero, mul_one]
    exact cs_unit (fun i => |r i|) _ (by simp only [sq_abs, hr]) (hl h0)
  · simp only [h1, one_mul]
    exact right_bound hd r f hr (hh h1)

private theorem kernel_factor (r t : ι → ℝ) (u : κ → ℂ) (a : κ → ℝ)
    (T : ι → κ → ℂ) (z : ℂ) :
    (∑ p : ι × κ, (r p.1 : ℂ) * (T p.1 p.2 * u p.2) *
      Complex.exp (z * ((t p.1 - a p.2 : ℝ) : ℂ))) =
    ∑ i, (r i : ℂ) * Complex.exp (z * (t i : ℂ)) *
      ∑ k, T i k * (u k * Complex.exp (z * ((-a k : ℝ) : ℂ))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sub_eq_add_neg, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private theorem kernel_variation (r t : ι → ℝ) (u : κ → ℂ) (a : κ → ℝ)
    (T : ι → κ → ℂ)
    (hrow : ∀ i, ∑ k, T i k * u k = (r i : ℂ))
    (hcol : ∀ k, ∑ i, (r i : ℂ) * T i k = star (u k)) :
    (∑ p : ι × κ, ((r p.1 : ℂ) * (T p.1 p.2 * u p.2)).re * (t p.1 - a p.2)) =
    ∑ i, r i^2 * t i - ∑ k, ‖u k‖^2 * a k := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← Finset.sum_mul, ← Complex.re_sum, ← Finset.mul_sum, hrow, ← sq,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, ← Complex.re_sum, ← Finset.sum_mul, hcol, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Differentiation of the weighted strip estimate. The rows and columns
record a normalized Hermitian matrix in spectral and expansion coordinates. -/
theorem entropy_of_fourth_moment {d : ℝ} (hd : 0 < d)
    (r : ι → ℝ) (u : κ → ℂ) (a : κ → ℝ) (T : ι → κ → ℂ)
    (hr : ∑ i, r i^2 = 1)
    (hrow : ∀ i, ∑ k, T i k * u k = (r i : ℂ))
    (hcol : ∀ k, ∑ i, (r i : ℂ) * T i k = star (u k))
    (hl : ∀ v : κ → ℂ, (∀ k, ‖v k‖ = ‖u k‖) →
      ∑ i, ‖∑ k, T i k * v k‖^2 ≤ 1)
    (hh : ∀ v : κ → ℂ, (∀ k, ‖v k‖ = ‖u k‖ * Real.exp (-a k)) →
      ∑ i, ‖∑ k, T i k * v k‖^4 ≤ d⁻¹) :
    (∑ i, r i ^ 2 * (Real.log (r i^2) + Real.log d)) ≤ 4 * ∑ k, ‖u k‖^2 * a k := by
  let t i := (Real.log (r i^2) + Real.log d) / 4
  let c (p : ι × κ) := (r p.1 : ℂ) * (T p.1 p.2 * u p.2)
  let w (p : ι × κ) := t p.1 - a p.2
  have h0 : ∑ p, c p = 1 := by
    simp only [c, Fintype.sum_prod_type, ← Finset.mul_sum, hrow, ← sq,
      ← Complex.ofReal_pow, ← Complex.ofReal_sum, hr, Complex.ofReal_one]
  have hb (z : ℂ) (hz : z.re = 0 ∨ z.re = 1) :
      ‖∑ p, c p * Complex.exp (z * (w p : ℂ))‖ ≤ 1 := by
    unfold c w
    rw [kernel_factor]
    refine weighted_norm_bound hd r hr _ z hz ?_ ?_
    · intro h
      apply hl
      intro k
      simp [Complex.norm_exp, Complex.mul_re, h]
    · intro h
      apply hh
      intro k
      simp [Complex.norm_exp, Complex.mul_re, h]
  have H := exp_sum_derivative c w h0
    (fun z hz => hb z (.inl hz)) (fun z hz => hb z (.inr hz))
  unfold c w at H
  rw [kernel_variation r t u a T hrow hcol] at H
  unfold t at H
  simp only [← mul_div_assoc, ← Finset.sum_div] at H
  linarith only [H]

end TFIMCKG.Gross
