module
public import TFIMCKG.OrderedMeshIsingFields

/-! First-order lower bound on the response to a bounded field tilt. The
error depends only on the range of the exponent, hence remains uniform
over the time discretizations of a fixed finite volume. -/
public section
namespace TFIMCKG.Slope
open scoped Classical BigOperators

private theorem linear_point {F X A v : ℝ} (hF : |F| ≤ 1) (hX : |X| ≤ A)
    (hv : 0 ≤ v) (hA : v*A ≤ 1) :
    F + v * (F * X) ≤ Real.exp (v*X) * F + (v*A)^2 := by
  have hx : |v*X| ≤ v*A := by
    rw [abs_mul, abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left hX hv
  have he := Real.abs_exp_sub_one_sub_id_le (hx.trans hA)
  have hs : (v*X)^2 ≤ (v*A)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h : |(Real.exp (v*X) - 1 - v*X) * F| ≤ (v*A)^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hF).trans (he.trans hs)
  linarith only [(abs_le.mp h).1]

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem mean_mass (W F : SpinConfig V → ℝ) (hW : ∀ s, 0 < W s) :
    disorderedLawMean (disorderedSpinNormalized W) F * (∑ s, W s) = ∑ s, W s * F s := by
  have hz := disorderedSpinNormalized_den_pos W hW
  unfold disorderedLawMean disorderedSpinNormalized
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by field_simp

/-- A one-sided estimate sufficient for bounding the zero-field susceptibility.
Only nonnegativity of the two means at the endpoints is required. -/
theorem tilt_bound (W U F X : SpinConfig V → ℝ) (hW : ∀ s, 0 < W s)
    (hF : ∀ s, |F s| ≤ 1) {A v : ℝ} (hX : ∀ s, |X s| ≤ A)
    (hv : 0 ≤ v) (hA : v*A ≤ 1) (ht : ∀ s, U s = W s * Real.exp (v * X s))
    (m₀ : 0 ≤ disorderedLawMean (disorderedSpinNormalized W) F)
    (mv : 0 ≤ disorderedLawMean (disorderedSpinNormalized U) F) :
    v * disorderedLawMean (disorderedSpinNormalized W) (fun s => F s * X s) ≤
      Real.exp (v*A) * disorderedLawMean (disorderedSpinNormalized U) F + (v*A)^2 := by
  have hU (s) : 0 < U s := (ht s).symm ▸ mul_pos (hW _) (Real.exp_pos _)
  have hz := disorderedSpinNormalized_den_pos W hW
  have he : (∑ s, U s) ≤ Real.exp (v*A) * ∑ s, W s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [ht, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hX s)) hv)) (hW s).le
  have h₁ : 0 ≤ ∑ s, W s * F s := by
    rw [← mean_mass W F hW]
    exact mul_nonneg m₀ hz.le
  have h₂ : (∑ s, U s * F s) ≤ Real.exp (v*A) *
      disorderedLawMean (disorderedSpinNormalized U) F * ∑ s, W s := by
    rw [← mean_mass U F hU, mul_comm (Real.exp _), mul_assoc]
    exact mul_le_mul_of_nonneg_left he mv
  have hpoint (s : SpinConfig V) :
      W s * F s + v * (W s * (F s * X s)) ≤ U s * F s + (v*A)^2 * W s := by
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_left
      (linear_point (hF s) (hX s) hv hA) (hW s).le]
  have h := Finset.sum_le_sum (s := Finset.univ) fun s _ => hpoint s
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [mul_assoc, mean_mass W _ hW, add_mul]
  linarith only [h, h₁, h₂]

end TFIMCKG.Slope
