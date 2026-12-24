module
public import TFIMCKG.OrderedAnnulusCalibration

/-! A literal threshold beyond which the three calibrated test
probabilities dominate the common value n^{-1/2}. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem orderedAnnulus_rateCommon {c : ℝ} (hc : 0<c) {n : ℕ}
    (hn : 1≤n) (hthreshold : (1/c)^4 ≤ (n:ℝ)) :
    (n:ℝ)^(-(1/2):ℝ) ≤ c*(n:ℝ)^(-(1/4):ℝ) := by
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0<(n:ℝ) := zero_lt_one.trans_le hn'
  have hroot : 1/c ≤ (n:ℝ)^((1/4):ℝ) := by
    have hd := Real.rpow_le_rpow (show (0:ℝ)≤(1/c)^4 by positivity) hthreshold
      (show (0:ℝ)≤(1/4:ℝ) by norm_num)
    rw [← Real.rpow_natCast,← Real.rpow_mul (show 0≤1/c by positivity)] at hd
    norm_num at hd
    simpa only [one_div] using hd
  have hh : 1 ≤ c*(n:ℝ)^((1/4):ℝ) := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hroot
  have hy₀ := Real.rpow_nonneg hn₀.le (-(1/2):ℝ)
  have he : (n:ℝ)^((1/4):ℝ)*(n:ℝ)^(-(1/2):ℝ)=(n:ℝ)^(-(1/4):ℝ) := by
    rw [← Real.rpow_add hn₀]
    congr 1 <;> norm_num
  calc
    _ ≤ (c*(n:ℝ)^((1/4):ℝ))*(n:ℝ)^(-(1/2):ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hy₀
    _ = _ := by rw [mul_assoc,he]

theorem orderedAnnulus_literal_common_rate {D ζ b C K : ℝ} {n H : ℕ}
    (hD : 0≤D) (hζ : 0≤ζ) (hb : 0<b) (hC : 0<C) (hH : 0<H)
    (hRate : 3*ζ*D ≤ 1/8) (hn : 1≤n) :
    let c₁ := b*Real.exp (-7*ζ)
    let c₂ := Real.exp (-2*K)
    let c₃ := (1-Real.exp (-1))*min (b*Real.exp (-7*ζ)/(C*(8*D+1+H))) 1
    (1/c₁)^4 ≤ (n:ℝ) → (1/c₂)^4 ≤ (n:ℝ) → (1/c₃)^4 ≤ (n:ℝ) →
    (n:ℝ)^(-(1/2):ℝ) ≤ b*(n:ℝ)^(-(1/16):ℝ)*(n:ℝ)^(-(1/16):ℝ)*
        Real.exp (-ζ*(orderedAnnulusGapSize D n:ℝ)) ∧
    (n:ℝ)^(-(1/2):ℝ) ≤ Real.exp (-2*K) ∧
    (n:ℝ)^(-(1/2):ℝ) ≤
      1-Real.exp (-(b*Real.exp (-ζ*(orderedAnnulusGapSize D n:ℝ)))/
      (C*((orderedAnnulusWindowSize D n:ℝ)+H))) := by
  dsimp only
  intro h₁ h₂ h₃
  have h3pos : 0<(1-Real.exp (-1))*min (b*Real.exp (-7*ζ)/(C*(8*D+1+H))) 1 := by
    apply mul_pos
    · rw [sub_pos,show (1:ℝ)=Real.exp 0 from Real.exp_zero.symm,Real.exp_lt_exp]
      norm_num
    · apply lt_min <;> positivity
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  refine ⟨(orderedAnnulus_rateCommon (by positivity) hn h₁).trans
    (orderedAnnulus_joinRegular_rate hD hζ hb.le hRate hn), ?_,
    (orderedAnnulus_rateCommon h3pos hn h₃).trans (orderedAnnulus_joinAttach_rate hD hζ hb hC hRate hn H hH)⟩
  apply (orderedAnnulus_rateCommon (Real.exp_pos _) hn h₂).trans
  have he : (n:ℝ)^(-(1/4):ℝ) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (-(1/4):ℝ)≤0)).trans_eq (Real.rpow_zero _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he (Real.exp_pos (-2*K)).le

end TFIMCKG
