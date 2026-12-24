module

public import TFIMCKG.NewResults.Currents.Pooled
public import TFIMCKG.NewResults.Mask.Twist

/-!
# Pulling a sign change back to a two-sheet cover

Appendix I.5.1, p. 113, L4665–4676. Both lifts of a marked bond
receive the same sign. In the parity expansion this contributes a
single character of the odd graph, independent of all sheet choices.
The loss is nonnegative on every term of the ferromagnetic sum.
-/

public section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (s d : E → V)

/-- The pulled-back character multiplies the neutral-support sum, even for
arbitrary real base couplings. -/
theorem sheetPartition_pullback_eq_sum_supportWeight (J : E → ℝ) (p t : E → Bool) :
    sheetPartition s d (sheetSign t * J) p 0 0 =
      (Fintype.card (SpinConfig V) : ℝ) *
        ∑ Q : E → Bool, if binaryIncidence s d (binaryBit ∘ Q) = 0 then
          (if seamCharge Q t = 0 then (1 : ℝ) else -1) *
            (parityWeight J Q * ∑ ω, if supportNeutral s d Q ω p then
              supportWeight s d J Q ω else 0) else 0 := by
  rw [sheetPartition_eq_sum_supportWeight]
  simp only [parityWeight_sheetSign_mul, supportWeight,
    prod_cosh_sub_one_sheetSign_mul, mul_assoc]
  rfl

variable {J : E → ℝ}

/-- Unnormalized pullback inequality. At each even parity graph the
character loss is either zero or twice the weight, so we can remove the
neutrality restriction for an upper bound. -/
theorem sheetPartition_sub_pullback_le (hJ : 0 ≤ J) (p t : E → Bool) :
    sheetPartition s d J p 0 0 - sheetPartition s d (sheetSign t * J) p 0 0 ≤
      Real.exp (2 * fieldLogZ s d J 0) - Real.exp (2 * fieldLogZ s d (sheetSign t * J) 0) := by
  have h₀ (Q ω : E → Bool) : supportNeutral s d Q ω (fun _ => false) := by
    intro c _
    simp only [binaryBit_false, mul_zero, zero_mul, Finset.sum_const_zero]
  have he := sheetPartition_trivial s d J 0 0
  rw [add_zero, sub_zero, ← two_mul] at he
  rw [sheetPartition_pullback_eq_sum_supportWeight, exp_two_mul_fieldLogZ_eq_sum_supportWeight,
    ← he, sheetPartition_eq_sum_supportWeight, sheetPartition_eq_sum_supportWeight,
    ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Q _ => ?_) (Nat.cast_nonneg _)
  by_cases hQ : binaryIncidence s d (binaryBit ∘ Q) = 0
  · simp only [hQ, ite_true, ite_eq_left (h₀ _ _)]
    have hw : (∑ ω, if supportNeutral s d Q ω p then supportWeight s d J Q ω else 0) ≤
        ∑ ω, supportWeight s d J Q ω := by
      refine Finset.sum_le_sum fun ω _ => ?_
      split
      · exact le_rfl
      · exact supportWeight_nonneg s d J Q ω
    have h := mul_le_mul_of_nonneg_left hw (parityWeight_nonneg hJ Q)
    split
    · simp
    · simp only [neg_one_mul, sub_neg_eq_add]
      exact add_le_add h h
  · simp only [hQ, ite_false, le_refl]

/-- Both normalized comparisons of (I.9), with the denominator of the
signed cover given by its own unsigned partition. -/
theorem sheetPartition_pullback (hJ : 0 ≤ J) (p t : E → Bool) :
    let Z := Real.exp (fieldLogZ s d J 0)
    let D := fun u => Real.exp (fieldLogZ s d (sheetSign u * J) 0) / Z
    let R := sheetPartition s d J p 0 0 / Z ^ 2
    let T := sheetPartition s d (sheetSign t * J) p 0 0 / sheetPartition s d J p 0 0
    D p ≤ R ∧ R * (1 - T) ≤ 1 - (D t) ^ 2 := by
  have hZ := Real.exp_pos (fieldLogZ s d J 0)
  have hP := sheetPartition_pos s d J p 0 0
  dsimp only
  constructor
  · have h := Real.exp_le_exp.mpr (log_twist_le_log_sheetPartition s d hJ p)
    rw [Real.exp_add, Real.exp_log hP] at h
    rw [sq, ← div_div, div_le_div_iff_of_pos_right hZ, le_div_iff₀ hZ]
    exact h
  · have h := sheetPartition_sub_pullback_le s d hJ p t
    simp only [two_mul, Real.exp_add, ← sq] at h
    rw [one_sub_div hP.ne', div_mul_div_comm, mul_comm _ (sheetPartition s d J p 0 0),
      mul_div_mul_left _ _ hP.ne', div_pow, one_sub_div (pow_ne_zero _ hZ.ne'),
      div_le_div_iff_of_pos_right (pow_pos hZ _)]
    exact h

end TFIMCKG
