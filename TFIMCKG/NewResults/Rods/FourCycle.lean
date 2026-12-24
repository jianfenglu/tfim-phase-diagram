module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# The four-point conditional variance in Appendix L

For one pair of endpoints (p. 161, L5880), the directed flip energy counts
each edge twice. An exact midpoint identity gives the comparison constant
`C / 4` for any fiber whose largest mass is at most `C` times its smallest.
-/

public section

namespace TFIMCKG

open scoped ComplexConjugate

/-- The weighted mean minimizes squared error even for unnormalized masses. -/
private theorem weighted_mean_sq_error_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ x, 0 < w x) (f : ι → ℂ) (z : ℂ) :
    let m := (∑ x, (w x : ℂ) * f x) / ((∑ x, w x : ℝ) : ℂ)
    ∑ x, w x * ‖f x - m‖ ^ 2 ≤ ∑ x, w x * ‖f x - z‖ ^ 2 := by
  intro m
  have hW : 0 < ∑ x, w x := Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty
  have hcenter : ∑ x, (w x : ℂ) * (f x - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hW.ne')).symm
  have hcross := congrArg (fun a : ℂ => (a * conj (m - z)).re) hcenter
  simp only [Finset.sum_mul, mul_assoc, Complex.re_sum, Complex.re_ofReal_mul,
    zero_mul, Complex.zero_re] at hcross
  have hexpand (x : ι) :
      w x * ‖f x - z‖ ^ 2 =
        w x * ‖f x - m‖ ^ 2 + w x * ‖m - z‖ ^ 2 +
          2 * (w x * ((f x - m) * conj (m - z)).re) := by
    rw [← sub_add_sub_cancel (f x) m z, Complex.sq_norm, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross,
    mul_zero, add_zero, ← Finset.sum_mul]
  exact le_add_of_nonneg_right (mul_nonneg hW.le (sq_nonneg _))

/-- With center at the midpoint of one diagonal, the two cross terms
coming from the edges at either of the remaining vertices cancel. -/
private theorem four_cycle_midpoint (f : Bool × Bool → ℂ) :
    let z := (f (false, false) + f (true, true)) / 2
    ∑ x, ‖f x - z‖ ^ 2 =
      (∑ x, (‖f x - f (!x.1, x.2)‖ ^ 2 + ‖f x - f (x.1, !x.2)‖ ^ 2)) / 4 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.not_true, Bool.not_false,
    Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im]
  ring

/-- Four-cycle comparison for the conditional variance in Appendix L,
p. 161, L5880. The weights can be joint masses with the exterior fixed.
Both sides scale by the total mass of that fiber. -/
theorem four_cycle_variance_le (w : Bool × Bool → ℝ) (hw : ∀ x, 0 < w x)
    {C : ℝ} (hratio : ∀ x y, w x ≤ C * w y) (f : Bool × Bool → ℂ) :
    let m := (∑ x, (w x : ℂ) * f x) / ((∑ x, w x : ℝ) : ℂ)
    ∑ x, w x * ‖f x - m‖ ^ 2 ≤
      C / 4 * ∑ x, w x * (‖f x - f (!x.1, x.2)‖ ^ 2 + ‖f x - f (x.1, !x.2)‖ ^ 2) := by
  intro m
  let z := (f (false, false) + f (true, true)) / 2
  let E (x : Bool × Bool) := ‖f x - f (!x.1, x.2)‖ ^ 2 + ‖f x - f (x.1, !x.2)‖ ^ 2
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  calc
    ∑ x, w x * ‖f x - m‖ ^ 2
        ≤ ∑ x, w x * ‖f x - z‖ ^ 2 := weighted_mean_sq_error_le w hw f z
    _ ≤ ∑ x, w a * ‖f x - z‖ ^ 2 := Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_right (hmax x hx) (sq_nonneg _)
    _ = w a * ((∑ x, E x) / 4) := by
      rw [← Finset.mul_sum]
      exact congrArg (w a * ·) (four_cycle_midpoint f)
    _ = w a / 4 * ∑ x, E x := by ring
    _ ≤ C / 4 * ∑ x, w x * E x := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_assoc, div_mul_eq_mul_div C]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hratio a x) (by norm_num))
        (add_nonneg (sq_nonneg _) (sq_nonneg _))

end TFIMCKG
