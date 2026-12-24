module

public import TFIMCKG.NewResults.Charge.Count
public import TFIMCKG.NewResults.Charge.Reserve

/-!
# Pooling two cycles while retaining the first allocation

Appendix I.6.1, p. 115, L4744–4755. Reindex the second cycle by
total parity. When the first graph is even, the second is even
exactly when the total is even. The independent reserve then gives
the marks on the pooled support.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

private theorem cycleMass_pair_at (P Q : E → Bool) (F : (E → Bool) → ℝ) :
    (∏ e, Real.cosh (J e)) ^ 2 *
      (cycleMass s d J P * cycleMass s d J (exteriorSpinXor P Q) *
        ∑ ω, reserveWeight J ω * F (P ⊔ exteriorSpinXor P Q ⊔ ω)) =
    if binaryIncidence s d (binaryBit ∘ Q) = 0 then
      parityWeight J Q * ∑ ω : E → Bool,
        (∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1) *
          (allocationWeight s d (Q ⊔ ω) P * F (Q ⊔ ω))
    else 0 := by
  rw [cycleMass_eq, cycleMass_eq, binaryIncidence_xor]
  by_cases hp : binaryIncidence s d (binaryBit ∘ P) = 0
  · by_cases hq : binaryIncidence s d (binaryBit ∘ Q) = 0
    · simp only [allocationWeight, hp, hq, zero_add, ite_true]
      rw [← mul_assoc]
      exact sum_reserveWeight_pair J P Q F
    · simp [hp, hq]
  · simp [hp, allocationWeight]

/-- Observable of the total parity, pooled support and first parity,
in that order. Keeping the first parity permits its signed character. -/
theorem sum_cycleMass_pair_allocation
    (F : (E → Bool) → (E → Bool) → (E → Bool) → ℝ) :
    (∏ e, Real.cosh (J e)) ^ 2 *
      (∑ P, ∑ R, cycleMass s d J P * cycleMass s d J R *
        ∑ ω, reserveWeight J ω * F (exteriorSpinXor P R) (P ⊔ R ⊔ ω) P) =
    ∑ Q : E → Bool, if binaryIncidence s d (binaryBit ∘ Q) = 0 then
      parityWeight J Q * ∑ ω : E → Bool,
        (∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1) *
          ∑ P, allocationWeight s d (Q ⊔ ω) P * F Q (Q ⊔ ω) P
    else 0 := by
  let A (P Q : E → Bool) :=
    if binaryIncidence s d (binaryBit ∘ Q) = 0 then
      parityWeight J Q * ∑ ω : E → Bool,
        (∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1) *
          (allocationWeight s d (Q ⊔ ω) P * F Q (Q ⊔ ω) P)
    else 0
  calc
    _ = ∑ P, ∑ Q, A P Q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum]
      have hi : Function.Involutive (exteriorSpinXor P) := by
        intro R
        funext e
        simp [exteriorSpinXor]
      refine (Fintype.sum_equiv (hi.toPerm _) _ _ fun Q => ?_).symm
      rw [show (hi.toPerm _) Q = exteriorSpinXor P Q from rfl, hi Q]
      exact (cycleMass_pair_at s d J P Q (fun U => F Q U P)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q _ => ?_
      dsimp only [A]
      rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
      split
      · rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [← Finset.mul_sum]
      · rfl

end TFIMCKG
