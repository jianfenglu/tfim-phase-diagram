module

public import TFIMCKG.NewResults.Plateau.Costs
public import TFIMCKG.NewResults.Plateau.Critical
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Passing from the additive lift estimate to the rod gap

Appendix J.9.5, pp. 142–143, L5438–5454. In cylinder coordinates
the long direction is the second axis. The fixed-aspect floor is
used only after the aspect has been chosen. In particular the small
additive error need not be uniform in the aspect ratio.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter

def doubleSignRatio (K g : ℝ) (M w h : ℕ) :=
  Real.exp (cylinderLogZ K g (-K) (-K) M w h - cylinderLogZ K g K K M w h)

/-- Equation (J.43) with an arbitrary error at each sufficiently large fixed aspect. -/
def AdditiveLiftBound (K g : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
    let n := h*k
    Real.exp (-seamLoss K g K M h n) - 4*Real.exp (-coverLoss K g M n h) - ε ≤
      Real.exp (-coverLoss K g M h n) *
        (Real.exp (-seamLoss K g K M h (n+n)) + doubleSignRatio K g M h (n+n))

variable {K g : ℝ} {M h n : ℕ}

theorem doubleSignRatio_le (hK : 0 ≤ K) (hg : 0 < g) (M : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) :
    doubleSignRatio K g M h n ≤ Real.exp (-coverLoss K g M n h) := by
  have hd := seamLoss_nonneg_of_transfer hK g (-K) M h hn
  have ht := cylinderLogZ_twist_le_double hK hg M n hh
  rw [doubleSignRatio,Real.exp_le_exp,coverLoss]
  unfold seamLoss at hd ht
  rw [cylinderLogZ_swap K g K K M h n]
  rw [cylinderLogZ_swap K g (-K) K M h n] at hd
  linarith only [ht,hd]

private theorem small_ratio {x y : ℝ} (h : x - y ≤ Real.log (1/32)) :
    Real.exp (-y) ≤ Real.exp (-x) / 32 := by
  have ht := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by norm_num : (0:ℝ)<1/32), sub_eq_add_neg,
    add_comm,Real.exp_add,← neg_neg x, Real.exp_neg (-x),
    ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at ht
  linarith only [ht]

private theorem relative_loss_of_ratios {x y a b z ε : ℝ} (ha : 0 ≤ a)
    (hx : Real.exp (-x) - 4*Real.exp (-b) - ε ≤
      Real.exp (-a) * (Real.exp (-y) + z))
    (hb : Real.exp (-b) ≤ Real.exp (-x)/32)
    (hz : 0 ≤ z) (hzz : z ≤ Real.exp (-x)/32) (he : ε ≤ Real.exp (-x)/32) :
    a+y-x ≤ Real.log (4/3) := by
  have hl := mul_le_of_le_one_left hz (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  rw [mul_add] at hx
  rw [← Real.exp_le_exp,Real.exp_log (by norm_num : (0:ℝ)<4/3)]
  rw [show a+y-x = -x - (-a + -y) by ring,Real.exp_sub, Real.exp_add,
    div_le_iff₀ (by positivity)]
  linarith only [hl,hx,hb,hzz,he, Real.exp_pos (-x)]
theorem AdditiveLiftBound.relative_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (hg : 0 < g) (hl : AdditiveLiftBound (tfimThermalCriticalCoupling g) g) :
    RelativeCoverBound (tfimThermalCriticalCoupling g) g := by
  let K := tfimThermalCriticalCoupling g
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨C,hC,hs⟩ := critical_square_estimates hBG g hg
  obtain ⟨a,ha,hd⟩ := critical_traceDrop_of_inputs hBG g hg
  obtain ⟨u,v,_,hv,hv'⟩ := exists_cost_bounds hK hg ha hC hd hs
  obtain ⟨k₀,h₀⟩ := exists_nat_gt ((u - Real.log (1/32))/v)
  filter_upwards [hl,hv',eventually_ge_atTop k₀,eventually_ge_atTop 1] with k hk hc hk₀ hk₁
  have hu : u - v * k ≤ Real.log (1/32) := by
    have h : (k₀:ℝ) ≤ k := by exact_mod_cast hk₀
    linarith only [(div_lt_iff₀ hv).mp (h₀.trans_le h)]
  let ε := Real.exp (-(4*C + C*k))/32
  filter_upwards [hk ε (by unfold ε; positivity),eventually_ge_atTop 3] with h hh hh₃
  filter_upwards [hh,hc h hh₃,hs (h*k)] with M hm hcost hsq
  have hn := Nat.mul_pos (by omega : 0 < h) hk₁
  have hS := cylinderSpectrumOf hK g K M h
  refine relative_loss_of_ratios ((hS.excess_nonneg (h*k)).trans (hS.excess_le_coverLoss hn))
    hm (small_ratio (hcost.1.trans hu)) (Real.exp_pos _).le
    ((doubleSignRatio_le hK hg M (by omega) (by omega)).trans (small_ratio (hcost.2.trans hu))) ?_
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
    (seamLoss_le_aspect hK hg hC.le hh₃ hk₁ hsq))) (by norm_num)

theorem rod_polynomial_gap_of_additive_of_inputs
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g)
    (hl : AdditiveLiftBound (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg :=
  rod_polynomial_gap_of_relative_of_inputs hBG hDSS g hg (hl.relative_of_inputs hBG hg)

end TFIMCKG
