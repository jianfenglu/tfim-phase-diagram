module
public import TFIMCKG.ExteriorHeatGibbsSource

/-! Explicit quartic sources-to-heat clock for a two-dimensional region.
The retained normalization e and the constant 2 in the entropy/clock
bounds are harmless and are not dropped during the scalar proof. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem exterior_sqrt_exp_half (x : ℝ) : Real.sqrt (Real.exp x)=Real.exp (x/2) := by
  rw [show Real.exp x=(Real.exp (x/2))^2 by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring,Real.sqrt_sq (Real.exp_pos _).le]

theorem exterior_quartic_heat_small {A c s R : ℝ} (hA : A≤c*s) (hs : R≤s) :
    Real.sqrt (2*Real.exp A)*Real.sqrt (Real.sqrt (1/(Real.exp 1*Real.exp ((2*c+4)*s)))) ≤
      Real.sqrt 2*Real.exp (-R) := by
  have he : 1/(Real.exp 1*Real.exp ((2*c+4)*s))=Real.exp (-(1+(2*c+4)*s)) := by
    rw [←Real.exp_add,one_div,Real.exp_neg]
  rw [he,Real.sqrt_mul (by norm_num : (0:ℝ)≤2),exterior_sqrt_exp_half,exterior_sqrt_exp_half,
    exterior_sqrt_exp_half,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  nlinarith only [hA,hs]

theorem exterior_clock_ball_size_quad {R q N : ℝ} (hR : 0≤R) (hq : 0≤q)
    (hN : 0≤N) (h : N≤q*(1+R)^2) :
    (1+N+R)^2≤(1+q)^2*(1+R)^4 := by
  have h₁ : 1+R≤(1+R)^2 := by nlinarith only [hR,sq_nonneg R]
  have he : 1+N+R≤(1+q)*(1+R)^2 := by nlinarith only [h,h₁]
  have htwo := pow_le_pow_left₀ (by positivity : 0≤1+N+R) he 2
  exact htwo.trans_eq (by ring)

theorem exterior_clock_ball_size_coefficient {R N T c : ℝ} (hR : 0≤R) (hN : 0≤N)
    (h : N≤4*(1+R)^2) (hc : 0≤c) (hT : T≤c) :
    T*(1+N+R)^2 ≤ 25*c*(1+R)^4 := by
  have hh := exterior_clock_ball_size_quad hR (show (0:ℝ)≤4 by norm_num) hN h
  calc
    _ ≤ c*(1+N+R)^2 := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
    _ ≤ c*((1+(4:ℝ))^2*(1+R)^4) := mul_le_mul_of_nonneg_left hh hc
    _ = _ := by ring

theorem exterior_screen_clock_scalar_envelope {R N C A T : ℝ} (hR : 0≤R) (hN : 0≤N)
    (h : N≤4*(1+R)^2) (hC : C≤T) (hA : A≤T) (hT : 0≤T) :
    let s := (1+R)^4
    let t := Real.exp ((50*T+4)*s)
    let z := Real.exp (-R)
    let M := 1/(Real.exp 1*t)
    Real.sqrt (2*z)+Real.sqrt (2*Real.exp (C*(1+N+R)^2))*Real.sqrt (Real.sqrt M)+
      (z+(2*sechExpMoment Real.pi)^2*Real.sqrt (2*(Real.exp (A*(1+N+R)^2)*Real.sqrt M))) ≤
      (1+2*Real.sqrt 2+(2*sechExpMoment Real.pi)^2*Real.sqrt 2)*Real.exp (-R/2) := by
  intro s t z M
  have hs : R≤s := by
    unfold s
    have hq : 1+R≤(1+R)^2 := by nlinarith only [hR,sq_nonneg R]
    have hq₄ := pow_le_pow_left₀ (by positivity : 0≤1+R) hq 2
    rw [←pow_mul] at hq₄
    norm_num only [Nat.reduceMul] at hq₄
    linarith only [hq₄,hq]
  have hC' := exterior_clock_ball_size_coefficient hR hN h hT hC
  have hA' := exterior_clock_ball_size_coefficient hR hN h hT hA
  have h₁ := exterior_quartic_heat_small hC' hs
  have h₂ := exterior_quartic_heat_small hA' hs
  have hs' : (2*(25*T)+4)*s=(50*T+4)*s := by ring
  rw [hs'] at h₁ h₂
  change Real.sqrt (2*Real.exp (C*(1+N+R)^2))*Real.sqrt (Real.sqrt M)≤_ at h₁
  change Real.sqrt (2*Real.exp (A*(1+N+R)^2))*Real.sqrt (Real.sqrt M)≤_ at h₂
  have hW : Real.sqrt (2*(Real.exp (A*(1+N+R)^2)*Real.sqrt M)) =
      Real.sqrt (2*Real.exp (A*(1+N+R)^2))*Real.sqrt (Real.sqrt M) := by
    rw [←mul_assoc,Real.sqrt_mul (by positivity)]
  rw [hW]
  have hz : z≤Real.exp (-R/2) := Real.exp_le_exp.mpr (by linarith only [hR])
  have hz' : Real.sqrt (2*z)=Real.sqrt 2*Real.exp (-R/2) := by
    unfold z
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),exterior_sqrt_exp_half]
  rw [hz']
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg 2))
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg 2))
  have h₃ := mul_le_mul_of_nonneg_left h₂' (sq_nonneg (2*sechExpMoment Real.pi))
  nlinarith only [h₁',h₃,hz]

end TFIMCKG
