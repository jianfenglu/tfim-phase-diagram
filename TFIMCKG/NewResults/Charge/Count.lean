module

public import TFIMCKG.NewResults.Charge.Cycle
public import TFIMCKG.NewResults.Mask.Compatible

/-!
# Cycle allocations on a fixed support

Appendix I.6.1, p. 115, L4744–4755. Give each occupied edge a fair
allocation bit, then impose zero incidence. The vertex character sum
turns a signed allocation into a count of compatible colorings. This
counts isolated vertices and applies to labeled edges with loops.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V)

/-- The first parity must be even and contained in the support. Every
allowed allocation has one factor of a half per occupied edge. -/
def allocationWeight (U P : E → Bool) : ℝ :=
  if binaryIncidence s d (binaryBit ∘ P) = 0 then
    ∏ e, if U e then 1 / 2 else if P e then 0 else 1
  else 0

theorem allocationWeight_nonneg (U P : E → Bool) : 0 ≤ allocationWeight s d U P :=
  ite_nonneg (Finset.prod_nonneg fun _ _ => ite_nonneg (by norm_num)
    (ite_nonneg le_rfl zero_le_one)) le_rfl

private theorem allocation_char_edge (u p a b : Bool) :
    (∑ r : Bool, (if u then (1 : ℝ) / 2 else if r then 0 else 1) *
        simonChar false (binaryBit r * binaryBit p) *
        (if binaryBit r = 1 then spin a * spin b else 1)) =
      if u = true → a = (b ^^ p) then 1 else 0 := by
  cases u <;> cases p <;> cases a <;> cases b <;>
    norm_num [simonChar_zero, simonChar_one, spin]

variable [Fintype V]

private theorem allocation_char_expand (U P p : E → Bool) :
    (Fintype.card (SpinConfig V) : ℝ) *
      (allocationWeight s d U P * simonChar false (seamCharge P p)) =
    ∑ c : SpinConfig V, ∏ e, (if U e then (1 : ℝ) / 2 else if P e then 0 else 1) *
      simonChar false (binaryBit (P e) * binaryBit (p e)) *
      (if binaryBit (P e) = 1 then spin (c (s e)) * spin (c (d e)) else 1) := by
  have he :
      (∑ c : SpinConfig V, ∏ e, if binaryBit (P e) = 1 then
          spin (c (s e)) * spin (c (d e)) else 1) =
      if binaryIncidence s d (binaryBit ∘ P) = 0 then (Fintype.card (SpinConfig V) : ℝ)
      else 0 := by
    rw [binaryIncidence_eq_simonFlow, Fintype.card_fun, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat, ← simonChar_spin_sum]
    exact Finset.sum_congr rfl fun c _ => (simonChar_flow_product s d (binaryBit ∘ P) c).symm
  simp only [Finset.prod_mul_distrib, ← Finset.mul_sum, he, seamCharge, simonChar_sum,
    allocationWeight]
  split <;> ring

variable [inst : DecidableEq V]

/-- The signed allocation sum counts colorings that realize the twist
on each occupied edge, with two choices per component if consistent. -/
theorem sum_allocationWeight_char (U p : E → Bool) :
    (Fintype.card (SpinConfig V) : ℝ) *
      (∑ P, allocationWeight s d U P * simonChar false (seamCharge P p)) =
    if ∃ x, fkTwistCompatible s d p U x then
      (2 : ℝ) ^ Fintype.card (Quotient (fkClusterSetoid s d U)) else 0 := by
  rw [Subsingleton.elim inst (fun a b : V => Classical.propDecidable (a = b))]
  let _ : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  simp_rw [Finset.mul_sum, allocation_char_expand]
  rw [Finset.sum_comm]
  calc
    _ = ∑ c : SpinConfig V, if fkTwistCompatible s d p U c then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Fintype.prod_sum (fun e (r : Bool) =>
        (if U e then (1 : ℝ) / 2 else if r then 0 else 1) *
          simonChar false (binaryBit r * binaryBit (p e)) *
          (if binaryBit r = 1 then spin (c (s e)) * spin (c (d e)) else 1))]
      simp only [allocation_char_edge, Fintype.prod_ite_zero, Finset.prod_const_one]
      split
      next h => rw [ite_eq_left (show fkTwistCompatible s d p U c from h)]
      next h => rw [ite_eq_right (show ¬fkTwistCompatible s d p U c from h)]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
        card_fkTwistCompatible]
      split <;> simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero]

/-- With no twist the scaled mass counts all ordinary cluster colorings. -/
theorem sum_allocationWeight (U : E → Bool) :
    (Fintype.card (SpinConfig V) : ℝ) * (∑ P, allocationWeight s d U P) =
      (2 : ℝ) ^ Fintype.card (Quotient (fkClusterSetoid s d U)) := by
  have h : ∃ c, fkTwistCompatible s d (fun _ => false) U c :=
    ⟨fun _ => false, fun _ _ => rfl⟩
  simpa only [ite_eq_left h, seamCharge, binaryBit_false, mul_zero, Finset.sum_const_zero,
    simonChar_zero, mul_one] using sum_allocationWeight_char s d U (fun _ => false)

/-- An inconsistent twist cancels the entire signed allocation sum. -/
theorem sum_allocationWeight_char_eq_ite (U p : E → Bool) :
    (∑ P, allocationWeight s d U P * simonChar false (seamCharge P p)) =
      if ∃ x, fkTwistCompatible s d p U x then ∑ P, allocationWeight s d U P else 0 := by
  have h : (Fintype.card (SpinConfig V) : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ h
  rw [sum_allocationWeight_char, mul_ite, sum_allocationWeight, mul_zero]

end TFIMCKG
