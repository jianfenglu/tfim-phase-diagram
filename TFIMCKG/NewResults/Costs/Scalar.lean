module

public import TFIMCKG.NewResults.Contacts.Divergence
public import TFIMCKG.NewResults.Contacts.Good

/-!
# Uniform lower bounds for products of success probabilities

Appendix J.3.4–5, L5028–5042. For m at least linear in the aspect
and Δ = C k / log k, a factor (1 − exp(−d m / Δ)) raised to 4m
costs less than exp(b k) in inverse probability for every b > 0.
The upper cutoff on m is immaterial here.
-/

public noncomputable section
namespace TFIMCKG
open Filter Topology

theorem exp_neg_double_le_sub {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    Real.exp (-(2*x)) ≤ 1-x := by
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x)) (by linarith))
  nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx')]

theorem exp_neg_le_success_pow {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (h : 2*n*x ≤ y) : Real.exp (-y) ≤ (1-x)^n := by
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_double_le_sub hx hx') n)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith only [h]

variable {a b d C c : ℝ}

theorem eventually_contact_union (hd : 0 < d) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, 4*m*Real.exp (-(d*m)) ≤ c := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hd)
  filter_upwards [ht.eventually (ge_mem_nhds (by positivity : 0 < d*c/4))] with m h
  dsimp only [Function.comp_apply] at h
  rw [pow_one] at h
  apply le_of_mul_le_mul_left _ hd
  linarith only [h]

theorem exp_neg_le_flag_product (hd : 0 < d) (hΔ : 0 < C)
    {m : ℕ} (hl : 1 ≤ d*m/C) (hu : 8*C ≤ d*b) :
    Real.exp (-b) ≤ (1-Real.exp (-(d*m/C)))^(4*m) := by
  have hp := Real.add_one_le_exp (d*m/C)
  have h₂ : Real.exp (-(d*m/C)) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine exp_neg_le_success_pow (Real.exp_pos _).le h₂ ?_
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  push_cast
  have he : d*m ≤ Real.exp (d*m/C)*C := (div_le_iff₀ hΔ).mp (by linarith only [hp])
  apply le_of_mul_le_mul_left _ hd
  linarith only [he,mul_le_mul_of_nonneg_right hu (Real.exp_pos (d*m/C)).le]

theorem eventually_flag_product (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, a*k ≤ (m:ℝ) →
      Real.exp (-b*k) ≤ (1-Real.exp (-(d*m/(C*k/Real.log k))))^(4*m) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 1,ht.eventually (eventually_ge_atTop (C/(d*a))),
    ht.eventually (eventually_ge_atTop (8*C/(d*b)))] with k hk hl hu m hm
  dsimp only [Function.comp_apply] at hl hu
  have hlog := Real.log_pos (by exact_mod_cast hk : (1:ℝ) < k)
  have hΔ : 0 < C*k/Real.log k := by positivity
  rw [neg_mul]
  refine exp_neg_le_flag_product hd hΔ ?_ ?_
  · rw [le_div_iff₀ hΔ,one_mul,div_le_iff₀ hlog]
    have h₁ := (div_le_iff₀ (by positivity : 0 < d*a)).mp hl
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_right hm (mul_pos hd hlog).le]
  · rw [← mul_div_assoc,div_le_iff₀ hlog]
    have h₁ := (div_le_iff₀ (by positivity : 0 < d*b)).mp hu
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg k)]

theorem eventually_low_product (B : ℝ) (hb : 0 < b) (hd : 0 < d) (hC : 0 < C)
    {i : ℕ} (hi : i < 3) :
    ∀ᶠ k : ℕ in atTop,
      let x := Real.exp (-d*contactScale B k i/(C*k/Real.log k))
      x ≤ 1/6400 ∧ ∀ n : ℕ, (n:ℝ) ≤ contactScale B k (i+1) →
        Real.exp (-b*k) ≤ (1-x)^n := by
  have ht := (tendsto_contactScale_div_load B hC hi).const_mul_atTop_of_neg (neg_lt_zero.mpr hd)
  have he := Real.tendsto_exp_atBot.comp ht
  have hl := tendsto_contactScale_decay_div B hC hd hi
  filter_upwards [eventually_gt_atTop 0,he.eventually (ge_mem_nhds (by norm_num :
    (0:ℝ) < 1/6400)),hl.eventually (ge_mem_nhds (by positivity : 0 < b/2))]
    with k hk he' hl'
  dsimp only [Function.comp_apply] at he'
  rw [← mul_div_assoc] at he'
  refine ⟨he',fun n hn => ?_⟩
  rw [neg_mul]
  refine exp_neg_le_success_pow (Real.exp_pos _).le (he'.trans (by norm_num)) ?_
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < k)).mp hl'
  linarith only [hh,mul_le_mul_of_nonneg_right hn
    (Real.exp_pos (-d*contactScale B k i/(C*k/Real.log k))).le]

theorem eventually_contact_constant (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, Real.exp (-b*k) ≤ c := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr hb)
  exact (Real.tendsto_exp_atBot.comp ht).eventually (ge_mem_nhds hc)

end TFIMCKG
