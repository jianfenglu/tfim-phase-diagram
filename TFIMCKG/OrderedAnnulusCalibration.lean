module
public import TFIMCKG.OrderedAnnulusWindowFactors

/-! Literal p1/p2/p3 scale calibration. The logarithmic face window
and rounding loss are accounted exactly, and all three lower rates
eventually dominate n^{-1/2}. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology

def orderedAnnulusWindowSize (D : ℝ) (n : ℕ) : ℕ := ⌈D*Real.log (n:ℝ)⌉₊

def orderedAnnulusGapSize (D : ℝ) (n : ℕ) : ℕ := 3 * orderedAnnulusWindowSize D n+4

private theorem orderedAnnulus_window_cast {D : ℝ} {n : ℕ} (hD : 0 ≤ D) (hn : 1 ≤ n) :
    (orderedAnnulusWindowSize D n:ℝ) ≤ D*Real.log (n:ℝ)+1 := by
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact (Nat.ceil_lt_add_one (mul_nonneg hD (Real.log_nonneg hN))).le

theorem orderedAnnulus_gap_exp {D ζ : ℝ} {n : ℕ} (hD : 0 ≤ D) (hζ : 0 ≤ ζ)
    (hRate : 3*ζ*D ≤ 1/8) (hn : 1 ≤ n) :
    Real.exp (-7*ζ)*(n:ℝ)^(-(1/8):ℝ) ≤
      Real.exp (-ζ*(orderedAnnulusGapSize D n:ℝ)) := by
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hN₀ : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one hN
  have hLog := Real.log_nonneg hN
  have h := orderedAnnulus_window_cast hD hn
  rw [Real.rpow_def_of_pos hN₀,← Real.exp_add,Real.exp_le_exp]
  unfold orderedAnnulusGapSize
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left h hζ,mul_le_mul_of_nonneg_right hRate hLog]

theorem orderedAnnulus_logColorBound {D : ℝ} {n : ℕ} (hD : 0 ≤ D) (hn : 1 ≤ n)
    (H : ℕ) :
    (orderedAnnulusWindowSize D n:ℝ)+(H:ℝ) ≤
      (8*D+1+(H:ℝ))*(n:ℝ)^((1/8):ℝ) := by
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hN₀ : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one hN
  have hNpow := Real.one_le_rpow hN (by norm_num : (0:ℝ)≤1/8)
  have hNpow₀ := Real.rpow_pos_of_pos hN₀ ((1/8):ℝ)
  have hLog := Real.log_le_sub_one_of_pos hNpow₀
  rw [Real.log_rpow hN₀] at hLog
  have h := orderedAnnulus_window_cast hD hn
  have hH : 0 ≤ (H:ℝ) := by positivity
  nlinarith only [h,hD,mul_le_mul_of_nonneg_right hLog hD,
    mul_le_mul_of_nonneg_left hNpow (show (0:ℝ)≤1+(H:ℝ) by positivity)]

theorem orderedAnnulus_joinRegular_rate {D ζ b : ℝ} {n : ℕ} (hD : 0 ≤ D) (hζ : 0 ≤ ζ)
    (hb : 0 ≤ b) (hRate : 3*ζ*D ≤ 1/8) (hn : 1 ≤ n) :
    (b*Real.exp (-7*ζ))*(n:ℝ)^(-(1/4):ℝ) ≤
      b*(n:ℝ)^(-(1/16):ℝ)*(n:ℝ)^(-(1/16):ℝ)*
        Real.exp (-ζ*(orderedAnnulusGapSize D n:ℝ)) := by
  have hN : 0 < (n:ℝ) := by
    have h : 0<n := by omega
    exact_mod_cast h
  have h := mul_le_mul_of_nonneg_left (orderedAnnulus_gap_exp hD hζ hRate hn)
    (mul_nonneg (mul_nonneg hb (Real.rpow_nonneg hN.le (-(1/16):ℝ))) (Real.rpow_nonneg hN.le (-(1/16):ℝ)))
  convert h using 1
  rw [show (-(1/4):ℝ)=(-(1/16):ℝ)+(-(1/16):ℝ)+(-(1/8):ℝ) by norm_num,
    Real.rpow_add hN,Real.rpow_add hN]
  ring

private theorem orderedAnnulus_expSmall_mono {x y : ℝ} (h : x≤y) :
    1-Real.exp (-x) ≤ 1-Real.exp (-y) :=
  sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) 1

theorem orderedAnnulus_joinAttach_rate {D ζ b C : ℝ} {n : ℕ} (hD : 0 ≤ D)
    (hζ : 0 ≤ ζ) (hb : 0 < b) (hC : 0 < C) (hRate : 3*ζ*D ≤ 1/8)
    (hn : 1 ≤ n) (H : ℕ) (hH : 0 < H) :
    let c := b*Real.exp (-7*ζ)/(C*(8*D+1+H))
    (1-Real.exp (-1))*min c 1*(n:ℝ)^(-(1/4):ℝ) ≤
    1-Real.exp (-(b*Real.exp (-ζ*(orderedAnnulusGapSize D n:ℝ)))/
      (C*((orderedAnnulusWindowSize D n:ℝ)+H))) := by
  let c := b*Real.exp (-7*ζ)/(C*(8*D+1+H))
  let X := (n:ℝ)^((1/8):ℝ)
  let Y := (n:ℝ)^(-(1/4):ℝ)
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hN₀ : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one hN
  have hX : 0 < X := Real.rpow_pos_of_pos hN₀ _
  have hY : 0 < Y := Real.rpow_pos_of_pos hN₀ _
  have hY₁ : Y ≤ 1 := by
    exact (Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (-(1/4):ℝ)≤0)).trans_eq (Real.rpow_zero _)
  have hc : 0 < c := div_pos (mul_pos hb (Real.exp_pos _)) (mul_pos hC (by positivity))
  have hDen : 0 < C*((orderedAnnulusWindowSize D n:ℝ)+H) := by positivity
  have hDen' : 0 < (C*(8*D+1+H))*X := mul_pos (mul_pos hC (by positivity)) hX
  have hNumer := mul_le_mul_of_nonneg_left (orderedAnnulus_gap_exp hD hζ hRate hn) hb.le
  have hCol := mul_le_mul_of_nonneg_left (orderedAnnulus_logColorBound hD hn H) hC.le
  have hCY : c*Y ≤ (b*Real.exp (-ζ*(orderedAnnulusGapSize D n:ℝ)))/
      (C*((orderedAnnulusWindowSize D n:ℝ)+H)) := by
    calc
      _ = (b*Real.exp (-7*ζ)*(n:ℝ)^(-(1/8):ℝ))/((C*(8*D+1+H))*X) := by
        unfold c X Y
        have hup : (n:ℝ)^(-(1/4):ℝ) * (n:ℝ)^((1/8):ℝ) = (n:ℝ)^(-(1/8):ℝ) := by
          rw [← Real.rpow_add hN₀]
          congr 1 <;> norm_num
        rw [div_mul_eq_mul_div]
        apply (div_eq_div_iff (by positivity) (by positivity)).mpr
        linear_combination (b*Real.exp (-7*ζ)* (C*(8*D+1+H))) * hup
      _ ≤ _ := div_le_div₀ (by positivity) (by simpa only [mul_assoc] using hNumer) hDen (by nlinarith only [hCol])
  let m := min c 1 * Y
  have hm₀ : 0 ≤ m := mul_nonneg (le_min hc.le zero_le_one) hY.le
  have hm₁ : m ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (min_le_right c 1) hY.le).trans (by simpa using hY₁)
  have hm₂ := (mul_le_mul_of_nonneg_right (min_le_left c 1) hY.le).trans hCY
  change (1-Real.exp (-1))*min c 1*Y ≤ _
  rw [mul_assoc]
  have h := orderedAnnulus_windowLinear (K:=1) hm₀ hm₁
  simp only [one_mul] at h
  exact h.trans (by simpa only [neg_div] using orderedAnnulus_expSmall_mono hm₂)

end TFIMCKG
