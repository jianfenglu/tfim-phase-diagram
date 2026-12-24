module

public import TFIMCKG.NewResults.Quantile.Scales

/-!
# Size of a hub matching relative to a rod load

Appendix J.3.1, L4978–4982. Even the smallest scale eventually
dominates the load cutoff by a diverging factor.
-/

public section
namespace TFIMCKG
open Filter

theorem contactScale_zero_le (B : ℝ) {k i : ℕ} (hk : 1 < k)
    (hl : 1 ≤ Real.sqrt (Real.log k)) (hi : i < 3) :
    contactScale B k 0 ≤ contactScale B k i := by
  have hb : contactScale B k 0 ≤ (k:ℝ) :=
    div_le_self (Nat.cast_nonneg k) hl
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk.le
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact le_rfl
  · exact hb.trans (le_mul_of_one_le_right (Nat.cast_nonneg k)
      (Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _)))
  · exact hb.trans (le_self_pow₀ hk' (by decide : 3 ≠ 0))

theorem tendsto_contactScale_div_load (B : ℝ) {C : ℝ} (hC : 0 < C) {i : ℕ} (hi : i < 3) :
    Tendsto (fun k : ℕ => contactScale B k i / (C*k/Real.log k)) atTop atTop := by
  have hs := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_atTop_mono' atTop ?_ (hs.atTop_div_const hC)
  filter_upwards [hs.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1] with k hl hk
  have hlog := Real.log_pos (by exact_mod_cast hk : (1:ℝ) < k)
  have h₁ := div_le_div_of_nonneg_right (contactScale_zero_le B hk hl hi)
    (by positivity : 0 ≤ C*k/Real.log k)
  refine le_trans (le_of_eq ?_) h₁
  dsimp only [Function.comp_apply,contactScale]
  field_simp
  nlinarith only [Real.sq_sqrt hlog.le]

end TFIMCKG
