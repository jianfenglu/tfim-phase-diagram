module

public import TFIMCKG.NewResults.Charge.Fourier
public import TFIMCKG.NewResults.Charge.Pool

/-!
# Two cycle graphs and their pooled support

Appendix I.6.1, p. 115, L4738–4755. The independent reserve and the
XOR of the two parity graphs reproduce the pooled support expansion.
A character on the first parity imposes a consistency test on that
support. In the unsigned cover only component neutrality remains.
-/

public section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (s d : E → V) (J : E → ℝ)

/-- A character on the first cycle retains precisely those supports
on which the prescribed twist is compatible. -/
theorem sum_cycleMass_pair_char (p : E → Bool) (F : (E → Bool) → (E → Bool) → ℝ) :
    ((Fintype.card (SpinConfig V) : ℝ) * ∏ e, Real.cosh (J e)) ^ 2 *
      (∑ P, ∑ R, cycleMass s d J P * cycleMass s d J R *
        ∑ ω, reserveWeight J ω *
          (simonChar false (seamCharge P p) * F (exteriorSpinXor P R) (P ⊔ R ⊔ ω))) =
    (Fintype.card (SpinConfig V) : ℝ) *
      ∑ Q : E → Bool, if binaryIncidence s d (binaryBit ∘ Q) = 0 then
        parityWeight J Q * ∑ ω, supportWeight s d J Q ω *
          (if ∃ x, fkTwistCompatible s d p (Q ⊔ ω) x then F Q (Q ⊔ ω) else 0)
      else 0 := by
  have h := sum_cycleMass_pair_allocation s d J
    (fun Q U P => simonChar false (seamCharge P p) * F Q U)
  rw [mul_pow, mul_assoc, h, sq, mul_assoc]
  refine congrArg ((Fintype.card (SpinConfig V) : ℝ) * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [mul_ite, mul_zero]
  split
  · rw [mul_left_comm, Finset.mul_sum]
    refine congrArg (parityWeight J Q * ·) (Finset.sum_congr rfl fun ω _ => ?_)
    simp only [← mul_assoc (allocationWeight s d _ _), ← Finset.sum_mul]
    rw [mul_left_comm, ← mul_assoc (Fintype.card (SpinConfig V) : ℝ),
      sum_allocationWeight_char, supportWeight]
    split <;> ring
  · rfl

/-- Pool two independent parity graphs. The observable depends on
the total parity and the entire support, including the reserve. -/
theorem sum_cycleMass_pair (F : (E → Bool) → (E → Bool) → ℝ) :
    ((Fintype.card (SpinConfig V) : ℝ) * ∏ e, Real.cosh (J e)) ^ 2 *
      (∑ P, ∑ R, cycleMass s d J P * cycleMass s d J R *
        ∑ ω, reserveWeight J ω * F (exteriorSpinXor P R) (P ⊔ R ⊔ ω)) =
    (Fintype.card (SpinConfig V) : ℝ) *
      ∑ Q : E → Bool, if binaryIncidence s d (binaryBit ∘ Q) = 0 then
        parityWeight J Q * ∑ ω, supportWeight s d J Q ω * F Q (Q ⊔ ω)
      else 0 := by
  have h (U : E → Bool) : ∃ x, fkTwistCompatible s d (fun _ => false) U x :=
    ⟨fun _ => false, fun _ _ => rfl⟩
  simpa only [seamCharge, binaryBit_false, mul_zero, Finset.sum_const_zero, simonChar_zero,
    one_mul, ite_eq_left (h _)] using sum_cycleMass_pair_char s d J (fun _ => false) F

/-- The unsigned sheet partition requires zero aggregate charge on
every support component of the two parity graphs and the reserve. -/
theorem sheetPartition_eq_sum_cycleMass_pair (p : E → Bool) :
    sheetPartition s d J p 0 0 =
    ((Fintype.card (SpinConfig V) : ℝ) * ∏ e, Real.cosh (J e)) ^ 2 *
      (∑ P, ∑ R, cycleMass s d J P * cycleMass s d J R *
        ∑ ω, reserveWeight J ω *
          (if supportNeutral s d (exteriorSpinXor P R) (P ⊔ R ⊔ ω) p then 1 else 0)) := by
  have he (Q ω : E → Bool) :
      supportNeutral s d Q (Q ⊔ ω) p ↔ supportNeutral s d Q ω p := by
    simp only [supportNeutral, ← sup_assoc, sup_idem]
  rw [sheetPartition_eq_sum_supportWeight,
    sum_cycleMass_pair s d J (fun Q U => if supportNeutral s d Q U p then 1 else 0)]
  simp only [he, mul_ite, mul_one, mul_zero]

/-- For nonnegative couplings, the signed ratio is the probability of
a compatible twist under two cycles and an independent reserve. The
identity with normalization restored holds for all real couplings. -/
theorem cycleMass_pair_compatible (p : E → Bool) :
    signedRatio s d J p * (∑ P, cycleMass s d J P) ^ 2 =
      ∑ P, ∑ R, cycleMass s d J P * cycleMass s d J R *
        ∑ ω, reserveWeight J ω *
          (if ∃ x, fkTwistCompatible s d p (P ⊔ R ⊔ ω) x then 1 else 0) := by
  have hχ := sum_cycleMass_pair_char s d J p (fun _ _ => 1)
  have ha := sum_cycleMass_pair s d J
    (fun _ U => if ∃ x, fkTwistCompatible s d p U x then 1 else 0)
  have hc : ((Fintype.card (SpinConfig V) : ℝ) * ∏ e, Real.cosh (J e)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by positivity) (Finset.prod_pos fun _ _ => Real.cosh_pos _).ne')
  refine Eq.trans ?_ (mul_left_cancel₀ hc (hχ.trans ha.symm))
  rw [sq, ← mul_assoc, signedRatio_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun R _ => ?_
  rw [← Finset.sum_mul, sum_reserveWeight]
  ring

end TFIMCKG
