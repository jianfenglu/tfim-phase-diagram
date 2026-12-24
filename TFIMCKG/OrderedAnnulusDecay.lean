module
public import TFIMCKG.OrderedAnnulusCalibrationThreshold
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Actual decay rates for the stopping bound: the good-profile
tail is polynomial and the geometric stopping residual is smaller
than every inverse polynomial. -/
@[expose] public noncomputable section
namespace TFIMCKG

theorem orderedAnnulus_badProfile_power {c D : ℝ} {n : ℕ} (hc : 0 ≤ c) (hn : 1≤n) :
    Real.exp (-c*(orderedAnnulusWindowSize D n:ℝ)) ≤ (n:ℝ)^(-c*D) := by
  have hn₀ : 0 < (n:ℝ) := by
    have h : 0<n := by omega
    exact_mod_cast h
  rw [Real.rpow_def_of_pos hn₀,Real.exp_le_exp]
  unfold orderedAnnulusWindowSize
  nlinarith only [mul_le_mul_of_nonneg_left (Nat.le_ceil (D*Real.log (n:ℝ))) hc]

theorem orderedAnnulus_stopping_exponential (n N : ℕ) {c : ℝ} (hc : 0≤c)
    (hn : 1≤n) (hN : 0<N) (hRounds : c*(n:ℝ)≤N) :
    (1-(n:ℝ)^(-(1/2):ℝ))^N ≤ Real.exp (-(c*Real.sqrt (n:ℝ))) := by
  let p := (n:ℝ)^(-(1/2):ℝ)
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast hN
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0<(n:ℝ) := zero_lt_one.trans_le hn'
  have hp : p≤1 := (Real.rpow_le_rpow_of_exponent_le hn' (show (-(1/2):ℝ)≤0 by norm_num)).trans_eq (Real.rpow_zero _)
  have h₁ := Real.one_sub_div_pow_le_exp_neg (n:=N) (t:=p*(N:ℝ)) (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hN₀.le)
  rw [mul_div_cancel_right₀ _ hN₀.ne'] at h₁
  apply h₁.trans
  apply Real.exp_le_exp.mpr
  have hp₀ : 0≤p := Real.rpow_nonneg hn₀.le _
  have hLeft := mul_le_mul_of_nonneg_right hRounds hp₀
  have hr : (n:ℝ)*p=Real.sqrt (n:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have he : (n:ℝ)=(n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    conv_lhs => rw [he]
    unfold p
    rw [Real.rpow_one,mul_comm,← Real.rpow_add_one hn₀.ne']
    congr 1 <;> norm_num
  rw [mul_assoc,hr] at hLeft
  linarith only [hLeft]

theorem orderedAnnulus_exp_sqrt_inverse_power (n m : ℕ) {c : ℝ} (hc : 0<c) (hn : 1≤n) :
    Real.exp (-(c*Real.sqrt (n:ℝ))) ≤ ((2*m).factorial:ℝ)/(c^(2*m)*(n:ℝ)^m) := by
  let x := c * Real.sqrt (n:ℝ)
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0<(n:ℝ) := zero_lt_one.trans_le hn'
  have hx : 0<x := mul_pos hc (Real.sqrt_pos.mpr hn₀)
  have ha : (0:ℝ) < ((2*m).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h₁ := Real.pow_div_factorial_le_exp x hx.le (2*m)
  have h₂ := (div_le_iff₀ ha).mp h₁
  have h₃ := (le_div_iff₀ (pow_pos hx (2*m))).mpr
    (show Real.exp (-x)*x^(2*m) ≤ ((2*m).factorial:ℝ) by
      rw [Real.exp_neg,← div_eq_inv_mul]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (by nlinarith only [h₂]))
  have hSquare : (Real.sqrt (n:ℝ))^(2*m)=(n:ℝ)^m := by
    rw [pow_mul,Real.sq_sqrt hn₀.le]
  simpa only [show -x = -c*Real.sqrt (n:ℝ) by unfold x; ring, x, mul_pow,hSquare] using h₃

end TFIMCKG
