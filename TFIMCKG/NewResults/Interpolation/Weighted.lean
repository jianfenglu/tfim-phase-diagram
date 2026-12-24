module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Weighted scalar interpolation for the Schatten three-lines argument
in Appendix L, pp. 156–157, L5781–L5784. -/

public section

namespace TFIMCKG

open Complex Complex.HadamardThreeLines Set

variable {ι : Type*} [Fintype ι]

/-- The exponent has positive real part even on the closure, so the weight
is differentiable there even if its base vanishes. -/
private theorem interpolation_weight_diffContOnCl (w : ℝ) :
    DiffContOnCl ℂ (fun z : ℂ => (w : ℂ) ^ (1 - z)) (verticalStrip 0 (1 / 2)) := by
  have hcl : closure (verticalStrip 0 (1 / 2)) ⊆ {z : ℂ | z.re ≤ 1 / 2} :=
    closure_minimal (fun _ hz => hz.2.le) (isClosed_le continuous_re continuous_const)
  apply DifferentiableOn.diffContOnCl
  apply (differentiableOn_const (1 : ℂ) |>.sub differentiableOn_id).const_cpow
  refine Or.inr fun z hz => ?_
  exact sub_ne_zero.mpr (fun h => (lt_of_le_of_lt (hcl hz) one_half_lt_one).ne
    (congrArg Complex.re h.symm))

private theorem interpolation_weight_norm {w : ℝ} (hw : 0 ≤ w) {z : ℂ} (hz : z.re ≤ 1 / 2) :
    ‖(w : ℂ) ^ (1 - z)‖ = w ^ (1 - z.re) := by
  have h : (1 - z).re ≠ 0 := by
    rw [sub_re, one_re]
    exact (sub_pos.mpr (hz.trans_lt one_half_lt_one)).ne'
  rw [norm_cpow_eq_rpow_re_of_nonneg hw h, sub_re, one_re]

private theorem interpolation_weighted_right (f : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {b : ℝ} (hb : 0 ≤ b) (hf : (∑ i, ‖f i‖ ^ 2) ≤ b ^ 2)
    {z : ℂ} (hz : z.re = 1 / 2) :
    ‖∑ i, (w i : ℂ) ^ (1 - z) * f i‖ ≤ b := by
  have hsum : ∑ i, (Real.sqrt (w i)) ^ 2 = 1 := by
    simpa only [fun i => Real.sq_sqrt (hw i)] using hw1
  calc
    _ ≤ ∑ i, ‖(w i : ℂ) ^ (1 - z) * f i‖ := norm_sum_le _ _
    _ = ∑ i, Real.sqrt (w i) * ‖f i‖ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_mul, interpolation_weight_norm (hw i) hz.le, hz, sub_half, Real.sqrt_eq_rpow]
    _ ≤ Real.sqrt (∑ i, (Real.sqrt (w i)) ^ 2) * Real.sqrt (∑ i, ‖f i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ b := by
      rw [hsum, Real.sqrt_one, one_mul]
      exact Real.sqrt_le_iff.mpr ⟨hb, hf⟩

/-- Three-lines interpolation for a finite family bounded coordinatewise
on the left and in Euclidean norm on the right. The weights form an
arbitrary probability vector and may contain zero entries. -/
theorem norm_sum_weighted_le_of_strip (f : ι → ℂ → ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hf : ∀ i, DiffContOnCl ℂ (f i) (verticalStrip 0 (1 / 2)))
    (hM : ∃ M : ℝ, ∀ i z, z ∈ verticalClosedStrip 0 (1 / 2) → ‖f i z‖ ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hleft : ∀ z : ℂ, z.re = 0 → ∀ i, ‖f i z‖ ≤ a)
    (hright : ∀ z : ℂ, z.re = 1 / 2 → (∑ i, ‖f i z‖ ^ 2) ≤ b ^ 2)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    ‖∑ i, ((w i ^ (1 - s) : ℝ) : ℂ) * f i (s : ℂ)‖ ≤ a ^ (1 - 2 * s) * b ^ (2 * s) := by
  let g (z : ℂ) := ∑ i, (w i : ℂ) ^ (1 - z) * f i z
  have hg : DiffContOnCl ℂ g (verticalStrip 0 (1 / 2)) := by
    constructor
    · exact DifferentiableOn.fun_sum fun i _ =>
        (interpolation_weight_diffContOnCl (w i)).differentiableOn.mul (hf i).differentiableOn
    · exact continuousOn_finsetSum _ fun i _ =>
        (interpolation_weight_diffContOnCl (w i)).continuousOn.mul (hf i).continuousOn
  have hbound : BddAbove ((norm ∘ g) '' verticalClosedStrip 0 (1 / 2)) := by
    obtain ⟨M, hM⟩ := hM
    refine ⟨∑ _i : ι, M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, interpolation_weight_norm (hw i) hz.2]
    have hwi : w i ≤ 1 :=
      (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)).trans_eq hw1
    apply le_trans _ (hM i z hz)
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one (hw i) hwi (sub_nonneg.mpr (hz.2.trans one_half_lt_one.le)))
  have h0 (z : ℂ) (hz : z.re = 0) : ‖g z‖ ≤ a := by
    calc
      _ ≤ ∑ i, ‖(w i : ℂ) ^ (1 - z) * f i z‖ := norm_sum_le _ _
      _ ≤ ∑ i, a * w i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, mul_comm]
        refine mul_le_mul (hleft z hz i) ?_ (norm_nonneg _) ha
        rw [interpolation_weight_norm (hw i) (hz.le.trans (half_pos zero_lt_one).le), hz,
          sub_zero, Real.rpow_one]
      _ = a := by rw [← Finset.mul_sum, hw1, mul_one]
  have h1 (z : ℂ) (hz : z.re = 1 / 2) : ‖g z‖ ≤ b :=
    interpolation_weighted_right (fun i => f i z) w hw hw1 hb (hright z hz) hz
  have H := norm_le_interp_of_mem_verticalClosedStrip' (f := g) (half_pos zero_lt_one)
    (show (s : ℂ) ∈ verticalClosedStrip 0 (1 / 2) from ⟨hs.le, hs'⟩) hg hbound h0 h1
  rw [ofReal_re, sub_zero, sub_zero, div_eq_mul_inv, one_div, inv_inv, mul_comm s] at H
  simpa only [g, fun i => ofReal_cpow (hw i) (1 - s), ofReal_sub, ofReal_one] using H

end TFIMCKG
