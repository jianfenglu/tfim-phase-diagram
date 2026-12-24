module

public import TFIMCKG.NewResults.Hubs.Rounds
public import TFIMCKG.NewResults.Costs.Few
public import TFIMCKG.NewResults.Flags.Split

/-!
# The small cost of the many-hub alternative

Appendix J.3.5, L5034–5044. The quantitative retained count
sᵢ / 64000000 suffices. The first round uses at most three rods
per intermediate hub. For all three possible scales the loss
from the low vertices has sublinear logarithm by (J.13).
-/

public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

private theorem hub_cost_mul {x p₀ p₁ p₂ : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/64) (hp₀ : 1/32 ≤ p₀) (hp₁ : x ≤ p₁) (hp₂ : x ≤ p₂) :
    x*x*x ≤ p₀ * (p₁*(1/2)*p₂) := by
  have he : x ≤ p₀*(1/2) := by linarith
  refine (mul_le_mul (mul_le_mul he hp₁ hx (hx.trans he)) hp₂ (by positivity)
    (mul_nonneg (hx.trans he) (hx.trans hp₁))).trans_eq ?_
  ring

variable {a b C p : ℝ}

theorem eventually_hub_success (B : ℝ) (ha : 0 < a) (hC : 0 < C)
    (hp : 0 < p) (hp' : p ≤ 1) (hb : 0 < b) {i : ℕ} (hi : i < 3) :
    ∀ᶠ k : ℕ in atTop, ∀ {V R : Type} [Fintype V] [Fintype R]
      {m : ℕ} {visit : V → R → Prop} {rod : V → V → R} {E H : V → V → Prop},
      ContactData m (C*k/Real.log k) (contactScale B k) visit rod E H →
      a*k ≤ (m:ℝ) → ((lowVertices m E).card:ℝ) ≤ contactScale B k (i+1) →
      ∀ M : Finset (V × V), (∀ e ∈ M, H e.1 e.2) →
        (M : Set (V × V)).PairwiseDisjoint (fun e => ({e.1,e.2} : Finset V)) →
        contactScale B k i / 8000000 ≤ M.card →
        Real.exp (-b*k) ≤ fairFlagSuccess visit (1-(1-p)^2) := by
  have hb' : 0 < b/3 := by positivity
  have hu := eventually_contact_union (show (0:ℝ) < 1/2000 by norm_num)
    (show (0:ℝ) < 1/32 by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha
  have h₀ := eventually_contact_constant hb' (show (0:ℝ) < 1/64 by norm_num)
  have h₁ := eventually_flag_product ha hb' (show 0 < p^3/3/800 by positivity) hC
  have h₂ := eventually_low_product B hb' (show 0 < p^3/3/64000000 by positivity) hC hi
  filter_upwards [eventually_gt_atTop 1,ht.eventually (eventually_ge_atTop ((max N 3:ℕ):ℝ)),
    h₀,h₁,h₂] with k hk hkn hq hflags hlow V R _ _ m visit rod E H D hm hl M he hd hsize
  have hlog := Real.log_pos (by exact_mod_cast hk : (1:ℝ) < k)
  have hΔ : 0 < C*k/Real.log k := by positivity
  have hn : max N 3 ≤ m := by exact_mod_cast hkn.trans hm
  have hr := div_pos (contactScale_pos B hk i) (by norm_num : (0:ℝ) < 64000000)
  obtain ⟨hx,hx'⟩ := hlow
  have hlo := hx' _ hl
  have heq : -(p^3/3/64000000) * contactScale B k i =
      -(p^3/3)*(contactScale B k i/64000000) := by ring
  rw [heq] at hx hlo
  have hr' : contactScale B k i/64000000 ≤ (M.card:ℝ)/8 := by linarith only [hsize]
  refine le_trans ?_ (D.hubs_lower ⟨hp.le,hp'⟩ hΔ (by omega) he hd hr hr' hx)
  have hg := hN m (by omega)
  rw [show -((1/2000)*(m:ℝ)) = -(1/20)*((m:ℝ)/100) by ring] at hg
  have hmass : 1/32 ≤ 1/16 - 4*m*Real.exp (-(1/20)*((m:ℝ)/100)) := by linarith only [hg]
  have hf := hflags _ hm
  rw [show -(p^3/3/800*m/(C*k/Real.log k)) = -(p^3/3)*((m:ℝ)/800)/(C*k/Real.log k)
    by ring] at hf
  have hmul := hub_cost_mul (Real.exp_pos _).le hq hmass hlo hf
  rw [← Real.exp_add,← Real.exp_add,
    show -(b/3)*k + -(b/3)*k + -(b/3)*k = -b*k by ring] at hmul
  exact hmul

theorem eventually_fairFlagSuccess (B : ℝ) (ha : 0 < a) (hC : 0 < C)
    {g : ℝ} (hg : 0 < g) (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, ∀ {V R : Type} [Fintype V] [Fintype R]
      {m : ℕ} {visit : V → R → Prop} {rod : V → V → R} {E H : V → V → Prop},
      ContactData m (C*k/Real.log k) (contactScale B k) visit rod E H →
      a*k ≤ (m:ℝ) → Real.exp (-b*k) ≤ fairFlagSuccess visit (Real.exp (-4*g)) := by
  obtain ⟨p,hp,hp',he⟩ := exists_two_round_probability hg
  have hf := eventually_few_success B ha hC (Real.exp_pos (-4*g))
    (Real.exp_le_one_iff.mpr (by linarith)) hb
  have hh := (eventually_all_finset (Finset.range 3)).mpr
    (fun i hi => eventually_hub_success B ha hC hp hp' hb (Finset.mem_range.mp hi))
  filter_upwards [hf,hh] with k hf hh V R _ _ m visit rod E H D hm
  rcases D.alternative with hl | ⟨i,hi,hl,M,hM,hd,hsize⟩
  · exact hf D hm hl.le
  rw [← he]
  exact hh i (Finset.mem_range.mpr hi) D hm hl.le M hM hd hsize

end TFIMCKG
