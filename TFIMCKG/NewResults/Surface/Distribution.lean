module

public import TFIMCKG.NewResults.Surface.Column
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Normalization and convexity of the free-height partition function

Appendix J.4.1 and J.4.3, pp. 127–128, L5094 and L5116–5119.
Normalize by the mass at height `d` and rescale each atom by `exp (-β)`.
The same spectral weights give log-convexity at all integer midpoints.
-/

public noncomputable section
namespace TFIMCKG

variable {K : ℝ} (hK : 0 ≤ K) (g : ℝ) (M W : ℕ)

include hK

/-- The mesh moment identity (J.21) before substituting the pressure
decomposition. The shift is arbitrary and the atoms need not be bounded by one. -/
theorem cylinderLogZ_free_normalized_moments {d : ℕ} (hd : 1 ≤ d) (β : ℝ) :
    ∃ ν y : RodColumn W M → ℝ, (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ y i) ∧ (∑ i, ν i) = 1 ∧
      ∀ j : ℕ, (∑ i, ν i * y i ^ j) =
        Real.exp (cylinderLogZ K g K 0 M W ((j+1)*d) - cylinderLogZ K g K 0 M W d - j * β) := by
  obtain ⟨μ, x, hμ, hx, hm⟩ := cylinderLogZ_free_moments hK g M W hd
  let Z := Real.exp (cylinderLogZ K g K 0 M W d)
  have hZ : 0 < Z := Real.exp_pos _
  refine ⟨fun i => μ i / Z, fun i => x i / Real.exp β,
    fun i => div_nonneg (hμ i) hZ.le, fun i => div_nonneg (hx i) (Real.exp_pos _).le, ?_, ?_⟩
  · have hmass : (∑ i, μ i) = Z := by
      simpa only [zero_add, one_mul, pow_zero, mul_one] using (hm 0).symm
    rw [← Finset.sum_div, hmass, div_self hZ.ne']
  · intro j
    rw [Real.exp_sub, Real.exp_sub, Real.exp_nat_mul, hm j, div_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, div_mul_div_comm]

/-- Midpoint convexity with the periodic circumference fixed. -/
theorem cylinderLogZ_free_midpoint {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (habc : a + c = b + b) :
    2 * cylinderLogZ K g K 0 M W b ≤
      cylinderLogZ K g K 0 M W a + cylinderLogZ K g K 0 M W c := by
  obtain ⟨μ, x, hμ, hx, hm⟩ := cylinderLogZ_free_moments hK g M W (le_refl 1)
  have he (n : ℕ) (hn : 1 ≤ n) :
      Real.exp (cylinderLogZ K g K 0 M W n) = ∑ i, μ i * x i ^ (n-1) := by
    simpa only [Nat.mul_one, Nat.sub_add_cancel hn] using hm (n-1)
  rw [← Real.exp_le_exp, two_mul, Real.exp_add, ← sq, Real.exp_add, he a ha, he b hb, he c hc]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (hμ i) (pow_nonneg (hx i) _))
    (fun i _ => mul_nonneg (hμ i) (pow_nonneg (hx i) _)) ?_
  intro i _
  have h : (b-1)*2 = (a-1) + (c-1) := by omega
  rw [mul_pow, ← pow_mul, h, pow_add, sq, mul_mul_mul_comm]

/-- Discrete convexity in the free height from the very first row. -/
theorem cylinderLogZ_free_convex {h : ℕ} (hh : 1 ≤ h) :
    2 * cylinderLogZ K g K 0 M W (h+1) ≤
      cylinderLogZ K g K 0 M W h + cylinderLogZ K g K 0 M W (h+2) :=
  cylinderLogZ_free_midpoint hK g M W hh (by omega) (by omega) (by omega)

end TFIMCKG
