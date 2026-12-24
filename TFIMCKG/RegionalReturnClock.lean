module
public import TFIMCKG.RegionalResidualLocality

/-! The small-region physical clock is exponentially dominated by the
larger spatial buffer at the exact nested radii R ↦ R⁵. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators

theorem regional_nested_return_clock (θ A : ℝ) (hθ : 0<θ) :
    ∃ N : ℕ,2≤N ∧ ∀ {s R : ℕ}, N≤s → s^5≤R →
    0<R/4 ∧ s+R/4≤R/2 ∧
    Real.exp (A*(1+(s:ℝ))^4)*(2*(s:ℝ)+1)^2*Real.exp (-θ*((R/4:ℕ)-1:ℝ)) ≤
      (9*Real.exp (2*θ))*Real.exp (-(θ/8)*(R:ℝ)) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (8*(16*|A|+2)/θ)
  refine ⟨max 2 n,le_max_left _ _,?_⟩
  intro s R hs hR
  have hs₂ : 2≤s := (le_max_left ..).trans hs
  have h1 : (1:ℝ)≤s := by exact_mod_cast (by omega : 1≤s)
  have h0 : (0:ℝ)≤s := Nat.cast_nonneg _
  have h₄ : 4*s≤s^5 := by
    have hp : 2^4≤s^4 := Nat.pow_le_pow_left hs₂ _
    rw [pow_succ];nlinarith [Nat.mul_le_mul_right s hp]
  have hi : 0<R/4 := by omega
  refine ⟨hi,by omega,?_⟩
  have hl : 8*(16*|A|+2)≤θ*s := by
    have hn' : (n:ℝ)≤s := by exact_mod_cast (le_max_right 2 n).trans hs
    exact ((div_le_iff₀ hθ).mp (hn.trans hn')).trans_eq (mul_comm ..)
  have hA : A*(1+(s:ℝ))^4≤16*|A| *(s:ℝ)^4 := calc
    _ ≤ |A| *(1+(s:ℝ))^4 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |A| *(2*(s:ℝ))^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4) (abs_nonneg _)
    _ = _ := by ring
  have hcost : A*(1+(s:ℝ))^4 + 2*s ≤ (θ/8)*(R:ℝ) := by
    have hp : (s:ℝ)≤(s:ℝ)^4 := le_self_pow₀ h1 (by decide)
    have hb := mul_le_mul_of_nonneg_right hl (pow_nonneg h0 4)
    have hcast : (s:ℝ)^5≤R := by exact_mod_cast hR
    nlinarith only [hA,hp,hb,mul_le_mul_of_nonneg_left hcast hθ.le]
  have hRq : (R:ℝ)≤4*(R/4:ℕ)+4 := by exact_mod_cast (by omega : R≤4*(R/4)+4)
  have htail : A*(1+(s:ℝ))^4 + 2*s - θ*((R/4:ℕ)-1:ℝ)≤ 2*θ - (θ/8)*(R:ℝ) := by
    nlinarith only [hcost,mul_le_mul_of_nonneg_left hRq hθ.le]
  have hg : (2*(s:ℝ)+1)^2 ≤ 9*Real.exp (2*s) := calc
    _ ≤ (3*(s:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ (3*Real.exp (s:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (s:ℝ)]) _
    _ = _ := by rw [show (2*(s:ℝ))=(s:ℝ)+s by ring,Real.exp_add];ring
  calc
    _ ≤ Real.exp (A*(1+(s:ℝ))^4)*(9*Real.exp (2*s))*Real.exp (-θ*((R/4:ℕ)-1:ℝ)) := by gcongr
    _ = 9*Real.exp (A*(1+(s:ℝ))^4 + 2*s - θ*((R/4:ℕ)-1:ℝ)) := by
      rw [show A*(1+(s:ℝ))^4+2*s-θ*((R/4:ℕ)-1:ℝ) = (A*(1+(s:ℝ))^4+2*s) + (-θ*((R/4:ℕ)-1:ℝ)) by ring,
        Real.exp_add (A*(1+(s:ℝ))^4+2*s),Real.exp_add (A*(1+(s:ℝ))^4)];ring
    _ ≤ 9*Real.exp (2*θ - (θ/8)*(R:ℝ)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail) (by norm_num)
    _ = _ := by
      rw [show 2*θ-(θ/8)*(R:ℝ)=2*θ+(-(θ/8)*(R:ℝ)) by ring,Real.exp_add (2*θ)];ring

end TFIMCKG
