module

public import TFIMCKG.OrderedPoissonProductLaw

/-! Exponential integrability of the genuine total count on a bounded
interval. This supplies the domination for the cluster weight on a
common marked-Poisson probability space. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Exact Poisson exponential moments, including the integrability check
rather than relying on a formal power series for the value. -/
theorem poissonMeasure_powMoment (r : ℝ≥0) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun n : ℕ => q^n) (poissonMeasure r) ∧
      ∫ n : ℕ, q^n ∂(poissonMeasure r) = Real.exp ((r:ℝ)*(q-1)) := by
  have hs0 := NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*q)
  have hs1 := hs0.mul_left (Real.exp (-(r:ℝ)))
  have hs : HasSum (fun n : ℕ => (Real.exp (-(r:ℝ)) * (r:ℝ)^n / (n.factorial:ℝ)) * q^n)
      (Real.exp ((r:ℝ)*(q-1))) := by
    rw [show Real.exp ((r:ℝ)*(q-1)) = Real.exp (-(r:ℝ)) * NormedSpace.exp ((r:ℝ)*q) by
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring]
    convert hs1 using 1
    funext n
    simp [mul_pow,div_eq_mul_inv]
    ring
  have hi : Integrable (fun n : ℕ => q^n) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa [Real.norm_of_nonneg (pow_nonneg hq _),mul_assoc] using hs.summable
  refine ⟨hi,?_⟩
  rw [integral_poissonMeasure' hi]
  simpa [smul_eq_mul] using hs.tsum_eq

end TFIMCKG
