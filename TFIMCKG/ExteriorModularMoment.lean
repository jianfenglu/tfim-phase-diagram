module
public import TFIMCKG.ExteriorRegularization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite exponential-moment to fourth-moment estimate used in the
regularized modular-flow Taylor remainder of (4.8). -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

theorem modular_fourth_le_exp_shift {a : ℝ} (ha : 0≤a) (x : ℝ) :
    x^4≤16*a^4+384*Real.exp (|x|-a) := by
  nth_rw 1 [show x^4=|x|^4 by rw [←abs_pow,abs_of_nonneg (by positivity : 0≤x^4)]]
  by_cases hx : |x| ≤ 2*a
  · have h := pow_le_pow_left₀ (abs_nonneg x) hx 4
    calc
      |x|^4≤(2*a)^4 := h
      _≤16*a^4+384*Real.exp (|x|-a) := by linarith only [Real.exp_nonneg (|x|-a)]
  · have hy : 0≤|x|-a := by linarith
    have hpow := pow_le_pow_left₀ (abs_nonneg x) (show |x|≤2*(|x|-a) by linarith) 4
    have hexp := Real.pow_div_factorial_le_exp (|x|-a) hy 4
    norm_num at hexp
    calc
      |x|^4≤(2*(|x|-a))^4 := hpow
      _≤16*a^4+384*Real.exp (|x|-a) := by nlinarith only [hexp, pow_nonneg ha 4]

theorem modular_fourth_moment_bound {k : Type*} [Fintype k] (w ω : k→ℝ)
    {M : ℝ} (hM : 0≤M) (hw : ∀ j,0≤w j) (h1 : ∑j,w j≤1)
    (he : ∑j, w j * (Real.exp (ω j)+Real.exp (-ω j))≤M) :
    ∑j,w j*(ω j)^4≤16*(Real.log (1+M))^4+384 := by
  let a := Real.log (1+M)
  have ha : 0≤a := Real.log_nonneg (by linarith)
  have hexp₀ (x : ℝ) : Real.exp |x|≤Real.exp x+Real.exp (-x) := by
    by_cases h : 0≤x
    · rw [abs_of_nonneg h]; linarith only [Real.exp_nonneg (-x)]
    · rw [abs_of_nonpos (by linarith : x≤0)];linarith only [Real.exp_nonneg x]
  have hexp₁ : 0 < 1+M := by linarith
  have hexp₂ : Real.exp (-a) = (1+M)⁻¹ := by rw [Real.exp_neg, Real.exp_log hexp₁]
  have h : ∑ j, w j * Real.exp |ω j|≤M :=
    (Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hexp₀ _) (hw j)).trans he
  have h' : Real.exp (-a) * (∑ j, w j * Real.exp |ω j|)≤1 := by
    apply (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans
    rw [hexp₂,inv_mul_eq_div]
    exact (div_le_iff₀ hexp₁).mpr (by linarith)
  calc
    (∑j,w j*(ω j)^4)≤∑j,w j*(16*a^4+384*Real.exp (|ω j|-a)) :=
      Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (modular_fourth_le_exp_shift ha _) (hw j))
    _=16*a^4*(∑j,w j)+384*(Real.exp (-a) * (∑j,w j*Real.exp |ω j|)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [sub_eq_add_neg,Real.exp_add]
      ring
    _≤16*a^4+384 := by
      simpa using add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : 0≤16*a^4))
        (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ)≤384))

end TFIMCKG
