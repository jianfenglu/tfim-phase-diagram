module

public import TFIMCKG.NewResults.Currents.Pooled
public import TFIMCKG.OrderedFiniteContourPeierls

/-!
# The sum of the three cover partitions

Appendix I.2.1–I.2.3, pp. 108–109, L4542–4574 and I.3.2, p. 110,
L4606–4608. The four signed squares isolate the odd graphs with both
total charges zero. On those graphs a conditional support bound gives
the sum estimate (I.6), before division by the ordinary square.
-/

public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V)

/-- At fixed even parity and zero total charge, at least a proportion
`c` of the support weight has all component charges in a common line.
The inequality also applies when the conditioning mass is zero. -/
@[expose] def SupportSpan [DecidableEq E] (J : E → ℝ) (p q : E → Bool) (c : ℝ) : Prop :=
  ∀ Q : E → Bool, binaryIncidence s d (binaryBit ∘ Q) = 0 →
    seamCharge Q p = 0 → seamCharge Q q = 0 →
      c * (∑ ω, supportWeight s d J Q ω) ≤
        orderedMeasuredEventMass (supportWeight s d J Q) (fun ω =>
          supportNeutral s d Q ω p ∨ supportNeutral s d Q ω q ∨
            supportNeutral s d Q ω (fun e => p e ^^ q e))

theorem seamCharge_xor (Q p q : E → Bool) :
    seamCharge Q (fun e => p e ^^ q e) = seamCharge Q p + seamCharge Q q := by
  simp only [seamCharge, binaryBit_xor, mul_add, Finset.sum_add_distrib]

theorem seamCharge_false (Q : E → Bool) : seamCharge Q (fun _ => false) = 0 := by
  simp only [seamCharge, binaryBit_false, mul_zero, Finset.sum_const_zero]

private theorem four_charge_signs (a b : ZMod 2) (w : ℝ) :
    w + (if a = 0 then 1 else -1) * w + (if b = 0 then 1 else -1) * w +
      (if a + b = 0 then 1 else -1) * w = 4 * (if a = 0 ∧ b = 0 then w else 0) := by
  change w + simonChar false a * w + simonChar false b * w + simonChar false (a + b) * w = _
  rw [simonChar_add]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [simonChar, spin, ha, hb]
  ring

variable [DecidableEq V]

/-- At least one quarter of the ordinary two-replica weight has both
total charges zero. The other three terms in the character projection
are squares of real signed partitions. -/
theorem exp_two_mul_fieldLogZ_le_four_mul_sum_zero_charge (J : E → ℝ) (p q : E → Bool) :
    Real.exp (2 * fieldLogZ s d J 0) ≤
      4 * ((Fintype.card (SpinConfig V) : ℝ) * ∑ Q : E → Bool,
        if binaryIncidence s d (binaryBit ∘ Q) = 0 ∧ seamCharge Q p = 0 ∧ seamCharge Q q = 0
        then parityWeight J Q * ∑ ω, supportWeight s d J Q ω else 0) := by
  let F (t : E → Bool) := Real.exp (2 * fieldLogZ s d (sheetSign t * J) 0)
  have hF (t) : 0 ≤ F t := (Real.exp_pos _).le
  have h₀ : F (fun _ => false) = Real.exp (2 * fieldLogZ s d J 0) := by
    have h : sheetSign (fun _ : E => false) = 1 := by
      funext e
      rfl
    simp only [F, h, one_mul]
  calc
    _ ≤ F (fun _ => false) + F p + F q + F (fun e => p e ^^ q e) := by
      rw [← h₀]
      exact le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right (hF p)) (hF q)) (hF _)
    _ = _ := by
      simp only [F, exp_two_mul_fieldLogZ_eq_sum_supportWeight, ← mul_add,
        ← Finset.sum_add_distrib]
      rw [mul_left_comm (4 : ℝ), Finset.mul_sum _ _ (4 : ℝ)]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun Q _ => ?_)
      by_cases hQ : binaryIncidence s d (binaryBit ∘ Q) = 0
      · simp only [hQ, ite_true, true_and, seamCharge_false, seamCharge_xor, one_mul]
        exact four_charge_signs _ _ _
      · simp only [hQ, ite_false, false_and, mul_zero, add_zero]

private theorem eventMass_or_or_le {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (A B C : Ω → Prop) :
    orderedMeasuredEventMass w (fun x => A x ∨ B x ∨ C x) ≤
      orderedMeasuredEventMass w A + orderedMeasuredEventMass w B + orderedMeasuredEventMass w C := by
  simp only [orderedMeasuredEventMass, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases ha : A x <;> by_cases hb : B x <;> by_cases hc : C x <;>
    simp [ha, hb, hc, hw x, add_nonneg (hw x) (hw x)]

variable [inst : DecidableEq E] {J : E → ℝ}

/-- Equation (I.6) in unnormalized form, with the conditional constant
from the support estimate and the factor one quarter from total charge. -/
theorem cover_sum_ge (hJ : 0 ≤ J) (p q : E → Bool) {c : ℝ}
    (hc : 0 < c) (hspan : SupportSpan s d J p q c) :
    c / 4 * Real.exp (2 * fieldLogZ s d J 0) ≤
      sheetPartition s d J p 0 0 + sheetPartition s d J q 0 0 +
        sheetPartition s d J (fun e => p e ^^ q e) 0 0 := by
  rw [Subsingleton.elim inst (fun a b : E => Classical.propDecidable (a = b))] at hspan
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  refine (mul_le_mul_of_nonneg_left
    (exp_two_mul_fieldLogZ_le_four_mul_sum_zero_charge s d J p q) (by positivity : 0 ≤ c / 4)).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), mul_left_comm]
  simp only [sheetPartition_eq_sum_supportWeight, ← mul_add, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Q _ => ?_) (Nat.cast_nonneg _)
  by_cases hQ : binaryIncidence s d (binaryBit ∘ Q) = 0
  · simp only [hQ, ite_true, true_and, ← mul_add]
    have hp := parityWeight_nonneg hJ Q
    have hw := supportWeight_nonneg s d J Q
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (eventMass_or_or_le _ hw
      (fun ω => supportNeutral s d Q ω p) (fun ω => supportNeutral s d Q ω q)
      (fun ω => supportNeutral s d Q ω (fun e => p e ^^ q e))) hp)
    split
    next h =>
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hspan Q hQ h.1 h.2) hp
    next =>
      rw [mul_zero]
      exact mul_nonneg hp (orderedMeasuredEventMass_nonneg _ hw _)
  · simp only [hQ, ite_false, false_and, mul_zero, add_zero, le_refl]

end TFIMCKG
