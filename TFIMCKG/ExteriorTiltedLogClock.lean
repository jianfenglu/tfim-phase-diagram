module
public import TFIMCKG.ExteriorTiltedClockScalarAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! Literal logarithmic source radius for physical (6.6). The ceiling
never loses the required smallness at the high-clock tail, and its
eventual linear clearance is available uniformly in the volume. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Asymptotics

def exteriorTiltLogRadius (A R : ℝ) : ℕ :=
  ⌈(A*Real.log R)^4⌉₊

theorem exterior_tilt_log_radius_lower (A R : ℝ) (hA : 0≤A) (hR : 1≤R) :
    A*Real.log R≤Real.sqrt (Real.sqrt (exteriorTiltLogRadius A R:ℝ)) := by
  have h₀ := mul_nonneg hA (Real.log_nonneg hR)
  have h : (A*Real.log R)^4≤(exteriorTiltLogRadius A R:ℝ) := Nat.le_ceil _
  have h₁ : (A*Real.log R)^2≤Real.sqrt (exteriorTiltLogRadius A R:ℝ) := by
    apply (sq_le_sq₀ (sq_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    convert h using 1
    ring
  apply (sq_le_sq₀ h₀ (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
  exact h₁

theorem exterior_tilt_log_radius_upper (A R : ℝ) (hR : Real.exp 1≤R) :
    (exteriorTiltLogRadius A R:ℝ)≤(A^4+1)*(Real.log R)^4 := by
  have hR₀ : 0<R := (Real.exp_pos 1).trans_le hR
  have hLog : 1≤Real.log R := by
    rw [←Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hR
  have h₁ : 1≤(Real.log R)^4 := one_le_pow₀ hLog
  have h : (exteriorTiltLogRadius A R:ℝ)<(A*Real.log R)^4+1 :=
    Nat.ceil_lt_add_one (by positivity)
  calc
    _ ≤ (A*Real.log R)^4+1 := h.le
    _ ≤ (A*Real.log R)^4+(Real.log R)^4 := by gcongr
    _ = _ := by ring

theorem exterior_tilt_log_radius_tail (A a R : ℝ) (hA : 0≤A) (ha : 0≤a)
    (hR : 1≤R) (hPay : 2≤a*A) :
    R^2*Real.exp (-a*Real.sqrt (Real.sqrt (exteriorTiltLogRadius A R:ℝ)))≤1 := by
  have h₁ := mul_le_mul_of_nonneg_left (exterior_tilt_log_radius_lower A R hA hR) ha
  have h₂ := mul_le_mul_of_nonneg_right hPay (Real.log_nonneg hR)
  have h₃ : -a*Real.sqrt (Real.sqrt (exteriorTiltLogRadius A R:ℝ))≤-(2*Real.log R) := by
    nlinarith only [h₁,h₂]
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₃) (sq_nonneg R)).trans_eq
  rw [Real.exp_neg,two_mul,Real.exp_add,Real.exp_log (by linarith),←pow_two]
  exact mul_inv_cancel₀ (ne_of_gt (by positivity))

theorem exterior_tilt_log_radius_eventually_clear (A k c : ℝ)
    (hk : 0≤k) (hc : 0<c) :
    ∀ᶠ R : ℝ in atTop, k*((exteriorTiltLogRadius A R:ℝ)+1)≤c*R := by
  let K := k*(A^4+2)+1
  have hK : 0<K := by unfold K; positivity
  have he := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (show 0<(1:ℝ) by norm_num)).bound (div_pos hc hK)
  filter_upwards [he,eventually_ge_atTop (Real.exp 1)] with R hR hR'
  have hLog : 1≤Real.log R := by
    rw [←Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hR'
  have h₁ : 1≤(Real.log R)^4 := one_le_pow₀ hLog
  have h₂ := exterior_tilt_log_radius_upper A R hR'
  have hR₀ : 0≤R := (Real.exp_pos 1).le.trans hR'
  have hp : Real.log R ^ (4:ℝ)=(Real.log R)^4:=Real.rpow_natCast (Real.log R) 4
  have hR'' : ‖Real.log R ^ (4:ℝ)‖≤c/K*‖R‖ := by simpa only [Real.rpow_one] using hR
  rw [hp,Real.norm_of_nonneg (pow_nonneg (by linarith : 0≤Real.log R) (4:ℕ)),Real.norm_of_nonneg hR₀] at hR''
  have hP : K*(Real.log R)^4≤c*R := by
    have h : (Real.log R)^4≤(c*R)/K := by
      calc
        _ ≤ (c/K)*R := hR''
        _ = _ := by ring
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hK).mp h)
  calc
    _ ≤ k*((A^4+2)*(Real.log R)^4) := by
      apply mul_le_mul_of_nonneg_left _ hk
      nlinarith only [h₁,h₂]
    _ ≤ K*(Real.log R)^4 := by unfold K; nlinarith only [pow_nonneg (by linarith : 0≤Real.log R) 4]
    _ ≤ _ := hP

end TFIMCKG
