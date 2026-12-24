module
public import TFIMCKG.TransportPairedMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The stated stretched-exponential scalar transport estimate is sufficient
for the polynomial tester bound with constants that do not depend on volume. -/
@[expose] public noncomputable section
namespace TFIMCKG

/-- Every stretched exponential dominates each inverse integer power,
including at radius zero and with arbitrary positive exponent γ. -/
theorem transport_stretched_to_power (a γ : ℝ) (ha : 0<a) (hγ : 0<γ) (p : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ r : ℕ, Real.exp (-a*(r:ℝ)^γ)≤C/(1+(r:ℝ))^p := by
  let N : ℕ := ⌈(p:ℝ)/γ⌉₊
  let M : ℝ := (2:ℝ)^p*(N.factorial:ℝ)/a^N
  have hM : 0≤M := by dsimp only [M]; positivity
  refine ⟨1+M,by positivity,?_⟩
  intro r
  by_cases hz : r=0
  · simp [hz,Real.zero_rpow hγ.ne',hM]
  have h₁ : (1:ℝ)≤r := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
  have h₀ : (0:ℝ)≤r := Nat.cast_nonneg _
  have hx : (p:ℝ)≤γ*(N:ℝ) := by
    have hh : (p:ℝ)/γ≤(N:ℝ) := Nat.le_ceil _
    exact ((div_le_iff₀ hγ).mp hh).trans_eq (mul_comm ..)
  have hp : (r:ℝ)^p≤((r:ℝ)^γ)^N := by
    rw [←Real.rpow_mul_natCast h₀,←Real.rpow_natCast (r:ℝ) p]
    exact Real.rpow_le_rpow_of_exponent_le h₁ hx
  have he := (div_le_iff₀ (by positivity : 0<(N.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp _ (mul_nonneg ha.le (Real.rpow_nonneg h₀ γ)) N)
  have hh : (1+(r:ℝ))^p≤M*Real.exp (a*(r:ℝ)^γ) := by
    have h₁' : 0<a^N := pow_pos ha _
    have hf : (1+(r:ℝ))^p*a^N ≤ (2:ℝ)^p*(Real.exp (a*(r:ℝ)^γ)*(N.factorial:ℝ)) := calc
      (1+(r:ℝ))^p*a^N ≤ (2*(r:ℝ))^p*a^N :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) p) h₁'.le
      _ ≤ (2:ℝ)^p*(a*(r:ℝ)^γ)^N := by
        rw [mul_pow,mul_pow]
        calc
          _ ≤ (2:ℝ)^p*((r:ℝ)^γ)^N*a^N := by gcongr
          _ = _ := by ring
      _ ≤ (2:ℝ)^p*(Real.exp (a*(r:ℝ)^γ)*(N.factorial:ℝ)) := mul_le_mul_of_nonneg_left he (by positivity)
    exact ((le_div_iff₀ h₁').mpr hf).trans_eq (by dsimp only [M];ring)
  rw [neg_mul,Real.exp_neg,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (Real.exp (a*(r:ℝ)^γ))⁻¹*(M*Real.exp (a*(r:ℝ)^γ)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = M := by field_simp
    _ ≤ _ := by linarith

end TFIMCKG
