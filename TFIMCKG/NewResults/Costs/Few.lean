module

public import TFIMCKG.NewResults.Costs.Scalar
public import TFIMCKG.NewResults.Groups.Few

/-!
# The small cost of the few-low-vertices alternative

Appendix J.3.4, L5021–5030. All three costs are controlled uniformly
over m ≥ a k. This gives a lower bound at every positive exponential
rate, with the aspect threshold independent of the height and mesh.
-/

public noncomputable section
namespace TFIMCKG
open Filter Topology

variable {a b C p : ℝ}

theorem eventually_low_removal (B : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, ∀ m n : ℕ, a*k ≤ (m:ℝ) → (n:ℝ) ≤ contactScale B k 0 →
      n*200 ≤ m ∧ Real.exp (-b*k) ≤ (1/2:ℝ)^n := by
  have ht := tendsto_contactScale_zero_div B
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually (ge_mem_nhds (by positivity : 0 < a/200)),
    ht.eventually (ge_mem_nhds (by positivity : 0 < b / Real.log 2))]
    with k hk h₁ h₂ m n hm hn
  have hr : (0:ℝ) < k := by positivity
  constructor
  · have h₀ : (n:ℝ)*200 ≤ m := by linarith only [hm,hn,(div_le_iff₀ hr).mp h₁]
    exact_mod_cast h₀
  rw [one_div,inv_pow,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul,
    ← Real.exp_neg,Real.exp_le_exp]
  have he : (n:ℝ) / k ≤ b/Real.log 2 := (div_le_div_of_nonneg_right hn hr.le).trans h₂
  linarith only [(div_le_div_iff₀ hr hl).mp he]

theorem eventually_few_success (B : ℝ) (ha : 0 < a) (hC : 0 < C)
    (hp : 0 < p) (hp' : p ≤ 1) (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, ∀ {V R : Type} [Fintype V] [Fintype R]
      {m : ℕ} {visit : V → R → Prop} {rod : V → V → R} {E H : V → V → Prop},
      ContactData m (C*k/Real.log k) (contactScale B k) visit rod E H →
      a*k ≤ (m:ℝ) → ((lowVertices m E).card:ℝ) ≤ contactScale B k 0 →
      Real.exp (-b*k) ≤ fairFlagSuccess visit p := by
  have hθ := overlapFraction_pos
  have hc := centerProbability_pos
  have hb' : 0 < b/3 := by positivity
  have hu := eventually_contact_union (show 0 < (1/20)*overlapFraction by positivity)
    (show 0 < centerProbability/2 by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha
  have h₀ := eventually_contact_constant hb' (show 0 < centerProbability/2 by positivity)
  have h₁ := eventually_flag_product ha hb' (show 0 < (p^3/3)*(overlapFraction/4) by positivity) hC
  filter_upwards [eventually_gt_atTop 1,ht.eventually (eventually_ge_atTop (N:ℝ)),h₀,h₁,
    eventually_low_removal B ha hb'] with k hk hkn hq hr he V R _ _ m visit rod E H D hm hl
  have hlog := Real.log_pos (by exact_mod_cast hk : (1:ℝ) < k)
  have hΔ : 0 < C*k/Real.log k := by positivity
  have hm₀ : 0 < m := by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < a*k) hm
  have hn : N ≤ m := by exact_mod_cast hkn.trans hm
  obtain ⟨hsmall,hprice⟩ := he _ _ hm hl
  refine le_trans ?_ (D.few_lower ⟨hp.le,hp'⟩ hΔ hm₀ hsmall)
  have hg := hN m hn
  rw [show -((1/20)*overlapFraction*m) = -(1/20)*(overlapFraction*m) by ring] at hg
  have hi := hr m hm
  rw [show -((p^3/3)*(overlapFraction/4)*m/(C*k/Real.log k)) =
    -(p^3/3)*(overlapFraction*m/4)/(C*k/Real.log k) by ring] at hi
  have hc' : Real.exp (-(b/3)*k) ≤ centerProbability -
      4*m*Real.exp (-(1/20)*(overlapFraction*m)) := by linarith only [hq,hg]
  have hmul := mul_le_mul hprice (mul_le_mul hc' hi (Real.exp_pos _).le
    ((Real.exp_pos _).le.trans hc')) (by positivity) (by positivity)
  rw [← Real.exp_add,← Real.exp_add,show -(b/3)*k + (-(b/3)*k + -(b/3)*k) = -b*k by ring] at hmul
  exact hmul

end TFIMCKG
