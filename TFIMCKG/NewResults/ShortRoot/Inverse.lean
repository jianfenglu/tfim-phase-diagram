module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The finite ℓᵖ inversion at the end of L.2.2 (L5788).
The row estimate uses Jensen with the excess mass assigned to zero.
The column estimate then absorbs the defect without a volume factor. -/

public section

namespace TFIMCKG

variable {ι : Type*} [Fintype ι]

private theorem shortRoot_row_power {p : ℕ} (hp : 0 < p)
    (w d : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ d i)
    (hrow : ∑ i, w i ≤ 1 / 2) {a : ℝ} (ha : 0 ≤ a) :
    (a + ∑ i, w i * d i)^p ≤ (1/2) * (2*a)^p + ∑ i, w i * d i^p := by
  let v := 1 - ∑ i, 2 * w i
  have hv : 0 ≤ v := by
    unfold v
    rw [← Finset.mul_sum]
    linarith
  have hf : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x^p) := convexOn_pow p
  have h := hf.map_add_sum_le (t := Finset.univ) (p := d) (q := 0)
    (w := fun i => 2 * w i) (fun i _ => mul_nonneg (by norm_num) (hw i))
    (show v + ∑ i, 2*w i = 1 by unfold v; ring) (fun i _ => hd i) hv le_rfl
  simp only [smul_eq_mul, mul_zero, zero_pow hp.ne', zero_add, mul_assoc, ← Finset.mul_sum] at h
  have hsum : 0 ≤ ∑ i, w i * d i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hd i)
  have hj := hf.2 (show 2*a ∈ Set.Ici (0:ℝ) from by change 0 ≤ 2*a; positivity)
    (show 2 * ∑ i, w i*d i ∈ Set.Ici (0:ℝ) from by change 0 ≤ _; positivity)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, ← mul_assoc, one_div, inv_mul_cancel₀ (two_ne_zero (α := ℝ)),
    one_mul] at hj
  linarith only [h, hj]

/-- Uniform ℓᵖ estimate for the site defects. Row and column sums are
separate hypotheses, so a growing index type does not change the constant. -/
theorem shortRoot_sum_pow_le {p : ℕ} (hp : 0 < p) (w : ι → ι → ℝ)
    (d a : ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hd : ∀ i, 0 ≤ d i)
    (ha : ∀ i, 0 ≤ a i) (hrow : ∀ i, ∑ j, w i j ≤ 1/2)
    (hcol : ∀ j, ∑ i, w i j ≤ 1/2)
    (h : ∀ i, d i ≤ a i + ∑ j, w i j * d j) :
    ∑ i, d i ^ p ≤ ∑ i, (2 * a i) ^ p := by
  have hsum : ∑ i, d i^p ≤
      ∑ i, ((1/2) * (2*a i)^p + ∑ j, w i j * d j^p) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact (pow_le_pow_left₀ (hd i) (h i) p).trans
      (shortRoot_row_power hp (w i) d (hw i) hd (hrow i) (ha i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at hsum
  have hbound : (∑ j, ∑ i, w i j * d j^p) ≤ (1/2) * ∑ j, d j^p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j) (pow_nonneg (hd j) _)
  linarith only [hsum, hbound]

/-- Specialization to forcing bounded by C times the p-th root of the
local Gaussian energies. Neither a dimension factor nor a pointwise
positive lower bound on those energies occurs. -/
theorem shortRoot_defect_energy {p : ℕ} (hp : 0 < p) {C : ℝ} (hC : 0 ≤ C)
    (w : ι → ι → ℝ) (d q : ι → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hd : ∀ i, 0 ≤ d i) (hq : ∀ i, 0 ≤ q i) (hrow : ∀ i, ∑ j, w i j ≤ 1/2)
    (hcol : ∀ j, ∑ i, w i j ≤ 1/2)
    (h : ∀ i, d i ≤ C * (q i)^((p : ℝ)⁻¹) + ∑ j, w i j * d j) :
    ∑ i, d i ^ p ≤ (2*C)^p * ∑ i, q i := by
  refine (shortRoot_sum_pow_le hp w d (fun i => C * (q i)^((p : ℝ)⁻¹)) hw hd
    (fun i => mul_nonneg hC (Real.rpow_nonneg (hq i) _)) hrow hcol h).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_pow, ← Real.rpow_natCast ((q i)^((p : ℝ)⁻¹)) p,
    Real.rpow_inv_rpow (hq i) (by positivity)]

end TFIMCKG
