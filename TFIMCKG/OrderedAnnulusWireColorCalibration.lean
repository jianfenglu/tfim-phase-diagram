module
public import TFIMCKG.OrderedAnnulusCalibrationThreshold

/-! Paid color count for the same literal annular footprints used
by the wired p3 construction. This is only arithmetic calibration:
existence of the fixed positive reference crossing is a separate input. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem orderedAnnulusWire_exact_color_denominator (a w d : ℕ) :
    2*(2*(2*(3*a+4+w+d))+1) ≤ 24*(a+(w+d+2)) := by omega

theorem orderedAnnulusWire_exact_common_rate {D ζ b K : ℝ} {n : ℕ}
    (w d : ℕ) (hD : 0≤D) (hζ : 0≤ζ) (hb : 0<b) (hRate : 3*ζ*D≤1/8) (hn : 1≤n) :
    let H := w+d+2
    let a := orderedAnnulusWindowSize D n
    let l := orderedAnnulusGapSize D n
    let R := l+w+d
    let c₁ := b*Real.exp (-7*ζ)
    let c₂ := Real.exp (-2*K)
    let c₃ := (1-Real.exp (-1))*min (b*Real.exp (-7*ζ)/(24*(8*D+1+H))) 1
    (1/c₁)^4 ≤ (n:ℝ) → (1/c₂)^4 ≤ (n:ℝ) → (1/c₃)^4 ≤ (n:ℝ) →
    (n:ℝ)^(-(1/2):ℝ) ≤ b*(n:ℝ)^(-(1/16):ℝ)*(n:ℝ)^(-(1/16):ℝ)*Real.exp (-ζ*(l:ℝ)) ∧
    (n:ℝ)^(-(1/2):ℝ) ≤ Real.exp (-2*K) ∧
    (n:ℝ)^(-(1/2):ℝ) ≤ 1-Real.exp (-(b*Real.exp (-ζ*(l:ℝ)))/((2*(2*(2*R)+1):ℕ):ℝ)) := by
  intro H a l R c₁ c₂ c₃ h₁ h₂ h₃
  have h := orderedAnnulus_literal_common_rate (K:=K) (C:=24) (H:=H) hD hζ hb
    (by norm_num) (by unfold H; omega) hRate hn h₁ h₂ h₃
  have hDen : (((2*(2*(2*R)+1):ℕ):ℝ))≤24*((a:ℝ)+H) := by
    have h := orderedAnnulusWire_exact_color_denominator a w d
    have hR : R=3*a+4+w+d := rfl
    rw [hR]
    exact_mod_cast h
  refine ⟨h.1,h.2.1,h.2.2.trans ?_⟩
  apply sub_le_sub_left
  apply Real.exp_le_exp.mpr
  rw [neg_div,neg_div]
  apply neg_le_neg
  apply div_le_div_of_nonneg_left (by positivity) (by positivity) hDen

end TFIMCKG
