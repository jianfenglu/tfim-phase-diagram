module

public import TFIMCKG.NewResults.Tile.Source

/-!
# Pool two parity graphs with prescribed sources

Appendix J.6.3, L5204–5209. At fixed total parity and support, the
first parity has to solve just one incidence equation. Changing the
split of the sources affects only this equation.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)
  (A B : V → SimonBit) (F : (E → Bool) → ℝ)

private theorem sourceParityMass_pair_at (P Q : E → Bool) :
    (∏ e, Real.cosh (J e)) ^ 2 *
      (sourceParityMass s d J A P * sourceParityMass s d J B (exteriorSpinXor P Q) *
        ∑ ω, reserveWeight J ω * F (P ⊔ exteriorSpinXor P Q ⊔ ω)) =
    if binaryIncidence s d (binaryBit ∘ Q) = A + B then
      parityWeight J Q * ∑ ω : E → Bool,
        (∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1) *
          (sourceAllocation s d A (Q ⊔ ω) P * F (Q ⊔ ω))
    else 0 := by
  rw [sourceParityMass_eq, sourceParityMass_eq, binaryIncidence_xor]
  by_cases hp : binaryIncidence s d (binaryBit ∘ P) = A
  · have he (x : V → SimonBit) : A + x = B ↔ x = A+B := by
      rw [← eq_sub_iff_add_eq',sub_eq_add_neg,ZModModule.neg_eq_self,add_comm B]
    rw [ite_eq_left hp,hp,he]
    by_cases hq : binaryIncidence s d (binaryBit ∘ Q) = A+B
    · simp only [sourceAllocation,hp,hq,ite_true]
      rw [← mul_assoc]
      exact sum_reserveWeight_pair J P Q F
    · simp [hq]
  simp [hp,sourceAllocation]

theorem sum_sourceParityMass_pair :
    (∏ e, Real.cosh (J e)) ^ 2 *
      (∑ P, ∑ R, sourceParityMass s d J A P * sourceParityMass s d J B R *
        ∑ ω, reserveWeight J ω * F (P ⊔ R ⊔ ω)) =
    ∑ Q : E → Bool, if binaryIncidence s d (binaryBit ∘ Q) = A + B then
      parityWeight J Q * ∑ ω : E → Bool,
        (∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1) *
          ((∑ P, sourceAllocation s d A (Q ⊔ ω) P) * F (Q ⊔ ω))
    else 0 := by
  have hi (P : E → Bool) : Function.Involutive (exteriorSpinXor P) := by
    intro R
    funext e
    simp [exteriorSpinXor]
  have hf (P : E → Bool) (f : (E → Bool) → ℝ) :
      ∑ R, f R = ∑ Q, f (exteriorSpinXor P Q) := (Equiv.sum_comp ((hi P).toPerm _) f).symm
  rw [mul_sum]
  conv_lhs =>
    arg 2
    ext P
    rw [hf P,mul_sum]
  simp_rw [sourceParityMass_pair_at]
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [sum_ite_irrel,sum_const_zero]
  split
  · rw [← mul_sum,sum_comm]
    simp only [← mul_sum,← sum_mul]
  rfl

/-- The source-switching identity before division. The first graph
is the free donor. The second graph has the two port sources. -/
theorem sourceParityMass_switch :
    (∑ P, ∑ R, cycleMass s d J P * sourceParityMass s d J (A+B) R *
        ∑ ω, reserveWeight J ω * (if AdmitsSource s d B (P ⊔ R ⊔ ω) then 1 else 0)) =
      simonSourceSum s d (Real.tanh ∘ J) B * simonSourceSum s d (Real.tanh ∘ J) A := by
  let G (U : E → Bool) : ℝ := if AdmitsSource s d B U then 1 else 0
  apply mul_left_cancel₀ (pow_ne_zero 2 (prod_pos fun e (_ : e ∈ univ) => Real.cosh_pos (J e)).ne')
  have h₁ := sum_sourceParityMass_pair s d J 0 (A+B) G
  have h₂ := sum_sourceParityMass_pair s d J B A (fun _ => 1)
  simp only [mul_one,sum_reserveWeight,← mul_sum,← sum_mul,sum_sourceParityMass] at h₂
  simp only [sourceParityMass_zero,zero_add,show sourceAllocation s d 0 = allocationWeight s d from rfl]
    at h₁
  rw [h₁,h₂,add_comm B A]
  simp only [G,sum_sourceAllocation]

end TFIMCKG
