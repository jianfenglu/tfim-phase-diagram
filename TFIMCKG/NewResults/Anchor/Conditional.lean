module

public import TFIMCKG.NewResults.Anchor.Marginal
public import Mathlib.Algebra.BigOperators.Expect
import TFIMCKG.NewResults.Charge.Detect

/-!
# Uniform parity conditional on the FK graph

Appendix J.9.4, p. 141, L5402. The conditional distribution is expressed
by an identity for all joint test functions. This formulation also covers
zero couplings without dividing by the FK mass of a particular support.
-/

public section
namespace TFIMCKG
open scoped BigOperators Classical

variable {V E : Type} [Fintype E] (s d : E → V)

/-- On the binary cycle space of `U`, the weight of an allocation depends
only on `U`. Outside this cycle space the weight vanishes. -/
theorem allocationWeight_average_eq_uniform (U : E → Bool) (F : (E → Bool) → ℝ) :
    (∑ P, allocationWeight s d U P * F P) / (∑ P, allocationWeight s d U P) =
      𝔼 P with binaryIncidence s d (binaryBit ∘ P) = 0 ∧ P ≤ U, F P := by
  let w := ∏ e, if U e then (1 : ℝ) / 2 else 1
  have hw : 0 < w := Finset.prod_pos fun _ _ => ite_pos (by norm_num) zero_lt_one
  have he (P : E → Bool) :
      allocationWeight s d U P =
        if binaryIncidence s d (binaryBit ∘ P) = 0 ∧ P ≤ U then w else 0 := by
    split
    next hp =>
      rw [allocationWeight, ite_eq_left hp.1]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases hu : U e = true
      · rw [ite_eq_left hu, ite_eq_left hu]
      · have h := mt (Bool.le_iff_imp.mp (hp.2 e)) hu
        rw [ite_eq_right hu, ite_eq_right h, ite_eq_right hu]
    next hp =>
      exact le_antisymm (not_lt.mp (mt (allocationWeight_pos_iff s d).mp hp))
        (allocationWeight_nonneg s d U P)
  rw [Finset.expect_eq_sum_div_card]
  simp only [he, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm _ w, mul_div_mul_left _ _ hw.ne']

variable [Fintype V]

theorem sum_allocationWeight_pos (U : E → Bool) : 0 < ∑ P, allocationWeight s d U P := by
  apply pos_of_mul_pos_right _ (Nat.cast_nonneg (Fintype.card (SpinConfig V)))
  rw [sum_allocationWeight]
  positivity

/-- Given the FK graph, use the normalized allocation weights to sample
the neutral parity graph. This form permits weighted sums over toggles. -/
theorem cycleMass_augment_eq_fkFreeAverage_allocation {J : E → ℝ} (hJ : 0 ≤ J)
    (F : (E → Bool) → (E → Bool) → ℝ) :
    (∑ P, cycleMass s d J P *
      ∑ ω, bernoulliProductMass (Real.tanh ∘ J) ω * F P (P ⊔ ω)) /
        (∑ P, cycleMass s d J P) =
      fkFreeAverage s d J (fun U =>
        (∑ P, allocationWeight s d U P * F P U) / (∑ P, allocationWeight s d U P)) := by
  rw [← cycleMass_augment_eq_fkFreeAverage s d hJ, cycleMass_augment_joint,
    cycleMass_augment_joint s d J (fun _ U =>
      (∑ P, allocationWeight s d U P * F P U) / (∑ P, allocationWeight s d U P))]
  simp only [← Finset.sum_mul, mul_div_cancel₀ _ (sum_allocationWeight_pos s d _).ne']

/-- Drawing FK first, then a uniform binary cycle in that graph, gives
the same joint distribution as parity followed by independent coins. -/
theorem cycleMass_augment_eq_fkFreeAverage_uniform {J : E → ℝ} (hJ : 0 ≤ J)
    (F : (E → Bool) → (E → Bool) → ℝ) :
    (∑ P, cycleMass s d J P *
      ∑ ω, bernoulliProductMass (Real.tanh ∘ J) ω * F P (P ⊔ ω)) /
        (∑ P, cycleMass s d J P) =
      fkFreeAverage s d J (fun U =>
        𝔼 P with binaryIncidence s d (binaryBit ∘ P) = 0 ∧ P ≤ U, F P U) := by
  rw [cycleMass_augment_eq_fkFreeAverage_allocation s d hJ]
  refine congrArg (fkFreeAverage s d J) (funext fun U => ?_)
  refine (allocationWeight_average_eq_uniform s d U (fun P => F P U)).trans ?_
  congr

end TFIMCKG
