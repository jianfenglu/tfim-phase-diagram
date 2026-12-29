module
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Boundary differentiation of a scalar exponential sum. This is the
three-lines step for the qubit Gross inequality. -/

public section
namespace TFIMCKG.Gross
open Complex.HadamardThreeLines Filter Set
open scoped Topology BigOperators

private theorem strip_derivative {f : ℂ → ℂ} {d : ℂ} (hd : HasDerivAt f d 0)
    (h0 : f 0 = 1) (hf : Differentiable ℂ f)
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1))
    (hl : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1)
    (hr : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ 1) : d.re ≤ 0 := by
  have hreal : HasDerivAt (fun t : ℝ => (f t).re) d.re 0 :=
    HasDerivAt.real_of_complex (show HasDerivAt f d ((0 : ℝ) : ℂ) by simpa using hd)
  apply le_of_tendsto hreal.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' f
    (show (t : ℂ) ∈ verticalClosedStrip 0 1 from ⟨ht.1.le, ht.2.le⟩)
    ⟨hf.differentiableOn, hf.continuous.continuousOn⟩ hb hl hr
  simp only [Real.one_rpow, mul_one] at h
  simp only [smul_eq_mul, zero_add, Complex.ofReal_zero, h0, Complex.one_re]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
    (sub_nonpos.mpr ((Complex.re_le_norm _).trans h))

/-- A contractive exponential sum taking the value one at the origin has
nonpositive real first variation. -/
theorem exp_sum_derivative {α : Type*} [Fintype α] (c : α → ℂ) (a : α → ℝ)
    (h0 : ∑ i, c i = 1)
    (hl : ∀ z : ℂ, z.re = 0 → ‖∑ i, c i * Complex.exp (z * (a i : ℂ))‖ ≤ 1)
    (hr : ∀ z : ℂ, z.re = 1 → ‖∑ i, c i * Complex.exp (z * (a i : ℂ))‖ ≤ 1) :
    ∑ i, (c i).re * a i ≤ 0 := by
  let f (z : ℂ) := ∑ i, c i * Complex.exp (z * (a i : ℂ))
  have hd : HasDerivAt f (∑ i, c i * (a i : ℂ)) 0 := by
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    simpa only [zero_mul, Complex.exp_zero, one_mul] using
      (((hasDerivAt_id' (0 : ℂ)).mul_const (a i : ℂ)).cexp.const_mul (c i))
  have hdiff : Differentiable ℂ f := by unfold f; fun_prop
  have hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨∑ i, ‖c i‖ * Real.exp |a i|, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hz.1).trans
      (mul_le_of_le_one_left (abs_nonneg _) hz.2)
  have h := strip_derivative hd (by simpa [f] using h0) hdiff hb hl hr
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] using h

end TFIMCKG.Gross
