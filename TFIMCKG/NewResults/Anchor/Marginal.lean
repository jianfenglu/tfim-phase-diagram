module

public import TFIMCKG.NewResults.Anchor.Augment
import TFIMCKG.NewResults.Charge.Fourier
import TFIMCKG.OrderedFKMeshMoments

/-!
# The FK marginal after parity augmentation

Appendix J.8.2, p. 135, L5298 and J.9.4, p. 141, L5402.
Summing over the first graph gives the number of colorings of the FK
clusters, divided by the number of unrestricted spin configurations.
Testing the identity on the constant one supplies the normalization.
-/

public section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V)

/-- Summing out the first graph leaves the unnormalized free FK weights,
up to a factor independent of the support. -/
theorem cycleMass_augment_marginal (J : E → ℝ) (F : (E → Bool) → ℝ) :
    (Fintype.card (SpinConfig V) : ℝ) *
      (∑ P, cycleMass s d J P *
        ∑ ω, bernoulliProductMass (Real.tanh ∘ J) ω * F (P ⊔ ω)) =
    (∏ e, (1 + Real.tanh (J e))) * ∑ U, fkFreeBondMarginal s d J U * F U := by
  rw [cycleMass_augment_joint s d J (fun _ U => F U), mul_left_comm]
  refine congrArg ((∏ e, (1 + Real.tanh (J e))) * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← Finset.sum_mul, fkFreeBondMarginal, fkFreeBondWeight_eq_two_pow_clusters,
    ← sum_allocationWeight]
  ring

/-- Sample the neutral parity graph first and add independent bonds of
probability `tanh (J e)`. The union has the ordinary free FK law. -/
theorem cycleMass_augment_eq_fkFreeAverage {J : E → ℝ} (hJ : 0 ≤ J) (F : (E → Bool) → ℝ) :
    (∑ P, cycleMass s d J P *
      ∑ ω, bernoulliProductMass (Real.tanh ∘ J) ω * F (P ⊔ ω)) /
        (∑ P, cycleMass s d J P) = fkFreeAverage s d J F := by
  have h₁ := cycleMass_augment_marginal s d J (fun _ => 1)
  simp only [mul_one, bernoulliProduct_totalMass] at h₁
  rw [fkFreeAverage, div_eq_div_iff (sum_cycleMass_pos s d J).ne'
    (fkFreePartition_pos s d J hJ).ne']
  apply mul_left_cancel₀ (show (Fintype.card (SpinConfig V) : ℝ) ≠ 0 by positivity)
  rw [← mul_assoc, cycleMass_augment_marginal, mul_left_comm (Fintype.card (SpinConfig V) : ℝ),
    h₁, fkFreePartition]
  ring

end TFIMCKG
