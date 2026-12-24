module

public import TFIMCKG.NewResults.Charge.Square
public import TFIMCKG.NewResults.Bootstrap.Seed
public import TFIMCKG.NewResults.Winding.Critical

/-!
# Uniform separation on critical squares

Appendix I.7.1, p. 116, L4772–4788. Supermultiplicativity of the
double sign gives the lower bound on the second charge probability
on every square with a winding lower bound. Choose one cutoff for
the two geometric tails before the height or mesh is specified.
-/

public section
namespace TFIMCKG
open Filter

private theorem opposite_lower {x z d : ℝ} (hd : d ≤ x) (hx : 1/64 ≤ 1-x)
    (hz : x^2 ≤ z) (hu : z ≤ x) {k : ℕ} (hk : (1-d)^k < (1/64:ℝ)^3/64)
    (hd₀ : 0 < d) :
    (1/64:ℝ)^3/32 ≤ (1-z)/4*((1-x-x+z)/4)-2*(1-x)^(k+1) := by
  have ha : (1/64:ℝ)/4 ≤ (1-z)/4 := by linarith only [hx,hu]
  have hb : (1/64:ℝ)^2/4 ≤ (1-x-x+z)/4 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hx 2,hz]
  have h := mul_le_mul ha hb (by norm_num) (by linarith only [ha])
  have he : (1-x)^(k+1) ≤ (1-d)^k := by
    refine le_trans (pow_le_pow_left₀ (by linarith only [hx]) (sub_le_sub_left hd 1) _) ?_
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (by linarith only [hd,hx]) _)
      (by linarith only [hd₀])
  linarith only [h,he,hk]

theorem critical_strict_square (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    ∃ d δ : ℝ, 0 < d ∧ 0 < δ ∧ ∀ n : ℕ, 3 ≤ n → ∀ᶠ M in atTop,
      let K := tfimThermalCriticalCoupling g
      d ≤ Real.exp (-seamLoss K g K M n n) ∧
        Real.exp (-seamLoss K g K M n n) + δ ≤ Real.exp (-coverLoss K g M n n) := by
  obtain ⟨C,hC,h⟩ := critical_square_estimates hBG g hg
  have hd := Real.exp_pos (-C)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by norm_num : 0 < (1/64:ℝ)^3/64)
    (sub_lt_self 1 hd)
  refine ⟨_, (1/64:ℝ)^3/32 * Real.exp (-4*g*(↑(2*k+1 : ℕ) : ℝ)),hd,
    by positivity,fun n hn => ?_⟩
  have : NeZero n := ⟨by omega⟩
  filter_upwards [h n,critical_squareWinding g hg (by omega : 2 ≤ n)
    (by norm_num : (1/64:ℝ) < 1/32)] with M hs hw
  have hl := Real.exp_le_exp.mpr (neg_le_neg (hs n hn le_rfl).2)
  obtain ⟨hz, hu, ht⟩ := square_opposite (tfim_thermalCriticalCoupling_pos hg.le).le hg M n k
  refine ⟨hl, ?_⟩
  rw [add_comm,← le_sub_iff_add_le]
  exact (mul_le_mul_of_nonneg_right (opposite_lower hl hw.le hz hu hk hd)
    (Real.exp_pos _).le).trans ht

end TFIMCKG
