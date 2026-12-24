module

public import TFIMCKG.NewResults.Charge.Cycle
public import TFIMCKG.NewResults.Mask.Compatible
public import TFIMCKG.OrderedFiniteContourCost

/-!
# Fourier coefficients of the two winding parities

Appendix I.6.1, p. 115, L4744–4748. One calculation keeps both
coordinates in the same parity graph, with the counting factor
independent of all bond signs.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

theorem cycleMass_signed (p P : E → Bool) :
    cycleMass s d (sheetSign p * J) P =
      simonChar false (seamCharge P p) * cycleMass s d J P := by
  rw [cycleMass_eq,cycleMass_eq,mul_ite,mul_zero]
  split
  · rw [seamCharge,simonChar_sum,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    cases P e <;> cases he : p e <;>
      simp [he,sheetSign,simonChar_zero,simonChar_one,spin,Real.tanh_neg]
  · rfl

theorem sum_cycleMass_eq_source :
    ∑ P, cycleMass s d J P = simonSourceSum s d (Real.tanh ∘ J) 0 := by
  let B : Bool ≃ SimonBit :=
    ⟨binaryBit, fun b => decide (b = 1), by intro b; cases b <;> decide,
      by intro b; rcases simonBit_eq_zero_or_one b with rfl | rfl <;> decide⟩
  unfold simonSourceSum
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl E) B) _ _ fun P => ?_
  rw [cycleMass,binaryIncidence_eq_simonFlow]
  rfl

variable [Fintype V] [inst : DecidableEq V]

theorem exp_fieldLogZ_eq_sum_cycleMass :
    Real.exp (fieldLogZ s d J 0) =
      ((Fintype.card (SpinConfig V):ℝ) * ∏ e, Real.cosh (J e)) * ∑ P, cycleMass s d J P := by
  rw [fieldLogZ,Real.exp_log (disorderedSpinNormalized_den_pos _
    (disorderedIsingWeight_pos _ _ _ _)),sum_cycleMass_eq_source]
  rw [Subsingleton.elim inst (fun a b : V => Classical.propDecidable (a = b))]
  let _ : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  have he := simonSpinWeight_sourceExpansion s d J 0
  simp only [Pi.zero_apply,simonChar_zero,Finset.prod_const_one,one_mul] at he
  simp only [disorderedIsingWeight,Pi.zero_apply,zero_mul,Finset.sum_const_zero,Real.exp_zero,
    mul_one,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [he,mul_comm _ ((2:ℝ)^Fintype.card V)]
  rfl

omit [DecidableEq V] in
theorem sum_cycleMass_pos : 0 < ∑ P, cycleMass s d J P := by
  have he := exp_fieldLogZ_eq_sum_cycleMass s d J
  have hp := Real.exp_pos (fieldLogZ s d J 0)
  rw [he] at hp
  exact pos_of_mul_pos_right hp (mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun _ _ => (Real.cosh_pos _).le))

def signedRatio (p : E → Bool) :=
  Real.exp (fieldLogZ s d (sheetSign p * J) 0 - fieldLogZ s d J 0)

theorem signedRatio_mul_sum (p : E → Bool) :
    signedRatio s d J p * ∑ P, cycleMass s d J P =
      ∑ P, simonChar false (seamCharge P p) * cycleMass s d J P := by
  have hc : (∏ e, Real.cosh ((sheetSign p * J) e)) = ∏ e, Real.cosh (J e) :=
    Finset.prod_congr rfl fun e _ => by cases he : p e <;> simp [sheetSign,he,Real.cosh_neg]
  have h := Real.exp_pos (fieldLogZ s d J 0)
  rw [exp_fieldLogZ_eq_sum_cycleMass] at h
  rw [signedRatio,Real.exp_sub,exp_fieldLogZ_eq_sum_cycleMass,exp_fieldLogZ_eq_sum_cycleMass,hc]
  simp_rw [cycleMass_signed]
  rw [div_mul_eq_mul_div, div_eq_iff h.ne']
  ring

theorem signedRatio_supermul (hJ : 0 ≤ J) (p q : E → Bool) :
    signedRatio s d J p * signedRatio s d J q ≤ signedRatio s d J (exteriorSpinXor p q) := by
  rw [signedRatio,signedRatio,signedRatio,← Real.exp_add,Real.exp_le_exp]
  unfold exteriorSpinXor
  linarith only [fieldLogZ_twist_add_le s d hJ p q]

omit [Fintype V] [DecidableEq V] in
private theorem test_charge (a b : ZMod 2) (x : ℝ) :
    (4 * (if a = 1 ∧ b = 0 then x else 0) =
      x - simonChar false a * x + simonChar false b * x - simonChar false (a+b) * x) ∧
    (4 * (if a = 1 ∧ b = 1 then x else 0) =
      x - simonChar false a * x - simonChar false b * x + simonChar false (a+b) * x) := by
  rcases simonBit_eq_zero_or_one a with rfl|rfl <;>
    rcases simonBit_eq_zero_or_one b with rfl|rfl <;>
    simp [simonChar,spin,show (1:ZMod 2)+1=0 by decide] <;> ring

theorem charge_fourier (p q : E → Bool) :
    let x := signedRatio s d J p
    let y := signedRatio s d J q
    let z := signedRatio s d J (exteriorSpinXor p q)
    let w := cycleMass s d J
    (4 * orderedMeasuredEventMass w (fun P => seamCharge P p = 1 ∧ seamCharge P q = 0) =
      (1-x+y-z) * ∑ P, w P) ∧
    (4 * orderedMeasuredEventMass w (fun P => seamCharge P p = 1 ∧ seamCharge P q = 1) =
      (1-x-y+z) * ∑ P, w P) := by
  dsimp only
  have he (P : E → Bool) : seamCharge P (exteriorSpinXor p q) =
      seamCharge P p + seamCharge P q := seamCharge_xor P p q
  simp only [orderedMeasuredEventMass,sub_mul,add_mul,one_mul,signedRatio_mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib,he]
  simp only [Finset.mul_sum]
  constructor <;> refine Finset.sum_congr rfl fun P _ => ?_
  · rw [← (test_charge (seamCharge P p) (seamCharge P q) (cycleMass s d J P)).1]
    congr
  · rw [← (test_charge (seamCharge P p) (seamCharge P q) (cycleMass s d J P)).2]
    congr

end TFIMCKG
