module

public import TFIMCKG.NewResults.Currents.Expand

/-!
# Parity and support expansions of two-sheet partitions

Appendix I.2.1, p. 108, L4542–4552. In the unsigned cover, the
aggregate seam charge must vanish on each support component. With both
copies twisted on the base graph, only the total charge enters, through
its sign. The identities hold for arbitrary real couplings.
-/

public section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (s d : E → V) (J : E → ℝ)

private theorem sum_color_eq_supportWeight (Q ω p : E → Bool) :
    (∑ c : SpinConfig V, simonChar false (seamCharge Q (fun e => p e && c (s e))) *
        (if fkColorCompatible s d (Q ⊔ ω) c then
          ∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1 else 0)) =
      if supportNeutral s d Q ω p then supportWeight s d J Q ω else 0 := by
  have hm (x y : ℝ) (P : Prop) [Decidable P] :
      x * (if P then y else 0) = (if P then x else 0) * y := by
    split
    · rfl
    · rw [mul_zero, zero_mul]
  simp_rw [hm, ← Finset.sum_mul, sum_simonChar_supportNeutral]
  rw [ite_mul, zero_mul, supportWeight]

/-- The two-sheet partition retains precisely the neutral supports of each
even parity graph. The power of two in the support weight counts isolated
vertices as well as components meeting an occupied edge. -/
theorem sheetPartition_eq_sum_supportWeight (p : E → Bool) :
    sheetPartition s d J p 0 0 = (Fintype.card (SpinConfig V) : ℝ) *
      ∑ Q : E → Bool, if binaryIncidence s d (binaryBit ∘ Q) = 0 then
        parityWeight J Q * ∑ ω : E → Bool, (if supportNeutral s d Q ω p then
          supportWeight s d J Q ω else 0) else 0 := by
  rw [sheetPartition_eq_sum_replicaMass]
  simp_rw [replicaMass_eq_sum_parityWeight, parityWeight_sheetSign_mul,
    prod_cosh_sub_one_sheetSign_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun Q _ => ?_)
  rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  split
  · simp only [mul_comm _ (parityWeight J Q), mul_assoc, ← Finset.mul_sum]
    refine congrArg (_ * ·) ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ => sum_color_eq_supportWeight s d J Q ω p
  · rfl

/-- The square of the signed base partition has exactly the same weights
as the ordinary pair of replicas, multiplied by the sign of total charge. -/
theorem exp_two_mul_fieldLogZ_eq_sum_supportWeight (t : E → Bool) :
    Real.exp (2 * fieldLogZ s d (sheetSign t * J) 0) =
      (Fintype.card (SpinConfig V) : ℝ) *
        ∑ Q : E → Bool, if binaryIncidence s d (binaryBit ∘ Q) = 0 then
          (if seamCharge Q t = 0 then (1 : ℝ) else -1) *
            (parityWeight J Q * ∑ ω, supportWeight s d J Q ω) else 0 := by
  have h₀ (Q ω : E → Bool) : supportNeutral s d Q ω (fun _ => false) := by
    intro c _
    simp only [binaryBit_false, mul_zero, zero_mul, Finset.sum_const_zero]
  have h := sheetPartition_eq_sum_supportWeight s d (sheetSign t * J) (fun _ => false)
  rw [sheetPartition_trivial, add_zero, sub_zero, ← two_mul] at h
  simp only [ite_eq_left (h₀ _ _), parityWeight_sheetSign_mul, supportWeight,
    prod_cosh_sub_one_sheetSign_mul, mul_assoc] at h
  exact h

end TFIMCKG
