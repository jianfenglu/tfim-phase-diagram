module

public import TFIMCKG.NewResults.Lift.Label

/-!
# Parity expansion with a single reversed crossing

Appendix J.9.5, L5422–5432. The agreement mask c selects the sheet
which carries the seam sign. On the surviving edges the mask is a
consistent labeling. The even marks keep the full support, including
edges with no odd occurrence.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} (s d : E → V) (p : E → Bool) (J : E → ℝ)

variable [Fintype E]

private theorem signedWeight_agree [Fintype V] (c x : SpinConfig V) :
    signedLiftWeight s d J p x (exteriorSpinXor (fun i => !(c i)) x) =
    disorderedIsingWeight s d (sheetSign (liftedSeam s p c) *
      (fun e => if c (s e) = (c (d e) ^^ p e) then 2 * J e else 0)) 0 x := by
  simp only [signedLiftWeight, disorderedIsingWeight, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, Real.exp_zero, mul_one, fkSpinWeight, ← Real.exp_sum]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  cases he : p e <;> cases hi : c (s e) <;> cases hj : c (d e) <;>
    simp [exteriorSpinXor,liftedSeam,sheetSign,he,hi,hj,spin_not] <;> ring

private theorem agreement_cosh (A : E → ℝ) :
    ∏ e, Real.cosh (A e) = ∑ ω : E → Bool, ∏ e, if ω e then Real.cosh (A e) - 1 else 1 := by
  rw [← Fintype.prod_sum (fun e (b : Bool) => if b then Real.cosh (A e) - 1 else 1)]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, sub_add_cancel]

private theorem agreement_term (c : SpinConfig V) (Q ω : E → Bool) :
    (∏ e, if ω e then Real.cosh (if c (s e) = (c (d e) ^^ p e) then 2 * J e else 0) - 1 else 1) *
      (∏ e, if Q e then Real.tanh (if c (s e) = (c (d e) ^^ p e) then 2 * J e else 0) else 1) =
    parityWeight J Q * (if fkTwistCompatible s d p (Q ⊔ ω) c then
      ∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1 else 0) := by
  rw [← Finset.prod_mul_distrib,parityWeight,fkTwistCompatible,mul_ite,mul_zero,
    ← Finset.prod_mul_distrib]
  refine Eq.trans ?_ ((Fintype.prod_ite_zero
    (p := fun e => (Q ⊔ ω) e = true → c (s e) = (c (d e) ^^ p e))
    (f := fun e => (if Q e then Real.tanh (2 * J e) else 1) *
      (if ω e then Real.cosh (2 * J e) - 1 else 1))).trans (by split <;> rfl))
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Pi.sup_apply]
  by_cases h : c (s e) = (c (d e) ^^ p e) <;> cases Q e <;> cases ω e <;>
    simp [h,mul_comm]
variable [Fintype V] [inst : DecidableEq V]

private theorem sum_signedWeight_agree (c : SpinConfig V) :
    (∑ x, signedLiftWeight s d J p x (exteriorSpinXor (fun i => !(c i)) x)) =
    (Fintype.card (SpinConfig V) : ℝ) * ∑ Q : E → Bool,
      if binaryIncidence s d (binaryBit ∘ Q) = 0 then
        simonChar false (seamCharge Q (liftedSeam s p c)) * (parityWeight J Q *
          ∑ ω : E → Bool, if fkTwistCompatible s d p (Q ⊔ ω) c then
            ∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1 else 0) else 0 := by
  let A := (fun e => if c (s e) = (c (d e) ^^ p e) then 2 * J e else 0)
  let t := liftedSeam s p c
  have hc : (∏ e, Real.cosh ((sheetSign t * A) e)) = ∏ e, Real.cosh (A e) :=
    Finset.prod_congr rfl fun e _ => by cases he : t e <;> simp [sheetSign,he,Real.cosh_neg]
  have h := exp_fieldLogZ_eq_sum_cycleMass s d (sheetSign t * A)
  rw [fieldLogZ,Real.exp_log (disorderedSpinNormalized_den_pos _
    (disorderedIsingWeight_pos _ _ _ _)),hc] at h
  simp_rw [signedWeight_agree]
  rw [h, mul_assoc,Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun Q _ => ?_)
  rw [cycleMass_signed, cycleMass_eq]
  split
  · rw [mul_left_comm,agreement_cosh,Finset.sum_mul,Finset.mul_sum (a := parityWeight J Q)]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun ω _ => agreement_term s d p J c Q ω)
  · rw [mul_zero,mul_zero]

private theorem sum_agreement_mark (Q ω : E → Bool)
    (hQ : binaryIncidence s d (binaryBit ∘ Q) = 0) :
    (∑ c, simonChar false (seamCharge Q (liftedSeam s p c)) *
      (if fkTwistCompatible s d p (Q ⊔ ω) c then
        ∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1 else 0)) =
    supportWeight s d J Q ω * (if ∃ x, fkTwistCompatible s d p (Q ⊔ ω) x then
      simonChar false (liftBit s d p Q (Q ⊔ ω)) else 0) := by
  rw [Subsingleton.elim inst
    (fun a b : V => Classical.propDecidable (a = b))]
  let _ : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  let a := simonChar false (liftBit s d p Q (Q ⊔ ω))
  let b := ∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1
  refine Eq.trans (b := ∑ c, if fkTwistCompatible s d p (Q ⊔ ω) c then a * b else 0)
    (Finset.sum_congr rfl fun c _ => ?_) ?_
  · by_cases hc : fkTwistCompatible s d p (Q ⊔ ω) c
    · unfold a b
      rw [ite_eq_left hc,ite_eq_left hc,liftBit_eq s d p hQ le_sup_left hc]
    · rw [ite_eq_right hc,ite_eq_right hc,mul_zero]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← Fintype.card_subtype,
    card_fkTwistCompatible,supportWeight]
  unfold a b
  split
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    ring
  · simp

/-- With the full support retained, compatibility enforces the ordinary
sign test and the selected crossings yield the additional character. -/
theorem sum_signedLiftWeight_support :
    (∑ x, ∑ y, signedLiftWeight s d J p x y) =
    (Fintype.card (SpinConfig V) : ℝ) * ∑ Q : E → Bool,
      if binaryIncidence s d (binaryBit ∘ Q) = 0 then
        parityWeight J Q * ∑ ω, supportWeight s d J Q ω *
          (if ∃ x, fkTwistCompatible s d p (Q ⊔ ω) x then
            simonChar false (liftBit s d p Q (Q ⊔ ω)) else 0)
      else 0 := by
  have reindex (x : SpinConfig V) :
      (∑ y, signedLiftWeight s d J p x y) =
      ∑ c : SpinConfig V, signedLiftWeight s d J p x
        (exteriorSpinXor (fun i => !(c i)) x) := by
    have hi : Function.Involutive (fun c : SpinConfig V => exteriorSpinXor (fun i => !(c i)) x) := by
      intro c
      funext i
      simp only [exteriorSpinXor]
      cases c i <;> cases x i <;> rfl
    exact (Equiv.sum_comp (hi.toPerm _) _).symm
  simp_rw [reindex]
  rw [Finset.sum_comm]
  simp_rw [sum_signedWeight_agree]
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun Q _ => ?_)
  rw [Finset.sum_ite_irrel,Finset.sum_const_zero]
  split
  next hQ =>
    simp only [mul_left_comm _ (parityWeight J Q),← Finset.mul_sum]
    refine congrArg (_ * ·) ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ => sum_agreement_mark s d p J Q ω hQ
  · rfl

end TFIMCKG
