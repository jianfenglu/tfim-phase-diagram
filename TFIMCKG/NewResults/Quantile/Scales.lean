module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scales for reflected contacts

Appendix J.2.5, p. 121, L4922–4936. With the load cutoff `Δ = D*k/log k`
from (J.9), the scaled costs in (J.10) vanish as the integer aspect tends
to infinity. The last scale is constant in the index from three onwards.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology

/-- The four thresholds for the number of vertices of low cross degree. -/
def contactScale (C : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => k / Real.sqrt (Real.log k)
  | 1 => k * Real.exp (Real.sqrt (Real.sqrt (Real.log k)))
  | 2 => (k : ℝ)^3
  | _ + 3 => 5 * Real.exp (C * k)

/-- The nested square roots in the second scale equal the fourth root in the text. -/
theorem contactScale_one_eq_rpow (C : ℝ) (k : ℕ) :
    contactScale C k 1 = k * Real.exp ((Real.log k) ^ ((1 : ℝ) / 4)) := by
  rw [contactScale, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Real.log_natCast_nonneg k)]
  norm_num

theorem contactScale_pos (C : ℝ) {k : ℕ} (hk : 1 < k) (i : ℕ) :
    0 < contactScale C k i := by
  have hk₁ : (1 : ℝ) < k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := zero_lt_one.trans hk₁
  have hl := Real.log_pos hk₁
  unfold contactScale
  split <;> positivity

/-- First assertion of (J.10), the initial threshold is sublinear. -/
theorem tendsto_contactScale_zero_div (C : ℝ) :
    Tendsto (fun k : ℕ => contactScale C k 0 / k) atTop (𝓝 0) := by
  have h := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine (h.const_div_atTop 1).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  dsimp only [Function.comp_apply, contactScale]
  rw [div_right_comm, div_self hk₀.ne']

private theorem tendsto_exp_contact (a : ℝ) {d : ℝ} (hd : 0 < d) {x y : ℕ → ℝ}
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop atTop) :
    Tendsto (fun k => Real.exp ((a + -d * y k) * x k)) atTop (𝓝 0) := by
  have h := tendsto_atBot_add_const_left _ a (hy.const_mul_atTop_of_neg (neg_lt_zero.mpr hd))
  exact Real.tendsto_exp_atBot.comp (h.atBot_mul_atTop₀ hx)

/-- Second assertion of (J.10) for each of the three successive pairs.
Here `D` is the constant `C_*` in the load cutoff (J.9). -/
theorem tendsto_contactScale_decay_div (C : ℝ) {D b : ℝ} (hD : 0 < D) (hb : 0 < b)
    {i : ℕ} (hi : i < 3) :
    Tendsto (fun k : ℕ => contactScale C k (i+1) *
      Real.exp (-b * contactScale C k i / (D * k / Real.log k)) / k) atTop (𝓝 0) := by
  have hn : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hn
  have ht := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hl)
  have hd := div_pos hb hD
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · refine (tendsto_exp_contact 1 hd ht ht).congr' ?_
    filter_upwards [hn.eventually_gt_atTop 1] with k hk
    have hk₀ : (0 : ℝ) < k := zero_lt_one.trans hk
    have hl₀ := Real.log_pos hk
    dsimp only [Function.comp_apply, contactScale]
    rw [add_mul, one_mul, mul_assoc, Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.exp_add]
    have he : -(b / D) * Real.sqrt (Real.log k) =
        -b * ((k : ℝ) / Real.sqrt (Real.log k)) / (D * k / Real.log k) := by
      field_simp
      rw [Real.sq_sqrt hl₀.le]
    rw [he]
    field_simp
  · refine (tendsto_exp_contact 2 hd hl (Real.tendsto_exp_atTop.comp ht)).congr' ?_
    filter_upwards [hn.eventually_gt_atTop 1] with k hk
    have hk₀ : (0 : ℝ) < k := zero_lt_one.trans hk
    have hl₀ := Real.log_pos hk
    dsimp only [Function.comp_apply, contactScale]
    rw [add_mul, Real.exp_add, two_mul, Real.exp_add, Real.exp_log hk₀]
    have he (x : ℝ) : -(b / D) * x * Real.log k =
        -b * ((k : ℝ) * x) / (D * k / Real.log k) := by field_simp
    rw [he]
    field_simp
  · have h := (tendsto_exp_contact C hd hn (hn.atTop_mul_atTop₀ hl)).const_mul 5
    refine (h.div_atTop hn).congr' ?_
    filter_upwards [hn.eventually_gt_atTop 1] with k hk
    have hk₀ : (0 : ℝ) < k := zero_lt_one.trans hk
    have hl₀ := Real.log_pos hk
    dsimp only [Function.comp_apply, contactScale]
    rw [add_mul, Real.exp_add, ← mul_assoc]
    have he : -(b / D) * (k * Real.log k) * k =
        -b * (k : ℝ)^3 / (D * k / Real.log k) := by field_simp
    rw [he]

end TFIMCKG
