module

public import TFIMCKG.NewResults.Currents.Character
public import TFIMCKG.NewResults.Slab.Replica
import TFIMCKG.ExteriorWeylBasis

/-!
# Odd edges and even marks at fixed disagreement

Appendix I.2.1, p. 108, L4542–4550. After changing the second spin to
its XOR with the first, a swap contributes a sign on the disagreement
color. Apply the high-temperature expansion there and expand each cosh
factor into a choice of an even mark. A nonzero contribution requires
constant color along both the odd edges and the marked edges.
-/

public section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V)

private theorem simonSourceSum_zero_eq_sum_binary (J : E → ℝ) :
    simonSourceSum s d J 0 =
      ∑ Q : E → Bool, if binaryIncidence s d (binaryBit ∘ Q) = 0 then
        simonWeight J (binaryBit ∘ Q) else 0 := by
  let B : Bool ≃ SimonBit :=
    ⟨binaryBit, fun b => decide (b = 1), by intro b; cases b <;> decide,
      by intro b; rcases simonBit_eq_zero_or_one b with rfl | rfl <;> decide⟩
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl E) B) _ _ fun Q => ?_
  rw [binaryIncidence_eq_simonFlow]
  rfl

private theorem prod_cosh_eq_sum_even (K : E → ℝ) :
    (∏ e, Real.cosh (K e)) =
      ∑ ω : E → Bool, ∏ e, if ω e then Real.cosh (K e) - 1 else 1 := by
  rw [← Fintype.prod_sum (fun e (b : Bool) => if b then Real.cosh (K e) - 1 else 1)]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, sub_add_cancel]

private theorem replica_weight_compatible (J : E → ℝ) (c : SpinConfig V) (Q ω : E → Bool) :
    (∏ e, if ω e then Real.cosh (replicaCoupling s d J c e) - 1 else 1) *
        simonWeight (fun e => Real.tanh (replicaCoupling s d J c e)) (binaryBit ∘ Q) =
      parityWeight J Q * (if fkColorCompatible s d (Q ⊔ ω) c then
        ∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1 else 0) := by
  rw [simonWeight, ← Finset.prod_mul_distrib, parityWeight, fkColorCompatible, mul_ite,
    mul_zero, ← Finset.prod_mul_distrib]
  refine Eq.trans ?_ ((Fintype.prod_ite_zero
    (p := fun e => (Q ⊔ ω) e = true → c (s e) = c (d e))
    (f := fun e => (if Q e then Real.tanh (2 * J e) else 1) *
      (if ω e then Real.cosh (2 * J e) - 1 else 1))).trans
        (by split <;> rfl))
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Pi.sup_apply, Function.comp_apply]
  by_cases hc : c (s e) = c (d e) <;> cases Q e <;> cases ω e <;>
    simp [replicaCoupling, hc, simonLocalWeight, mul_comm]

variable [Fintype V] [inst : DecidableEq V]

/-- At fixed disagreement colors the odd edges have zero incidence. Both
kinds of edge labels may be present at the same edge. -/
theorem replicaMass_eq_sum_parityWeight (J : E → ℝ) (c : SpinConfig V) :
    replicaMass s d J c = (Fintype.card (SpinConfig V) : ℝ) *
      ∑ Q : E → Bool, if binaryIncidence s d (binaryBit ∘ Q) = 0 then
        parityWeight J Q * ∑ ω : E → Bool, (if fkColorCompatible s d (Q ⊔ ω) c then
          ∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1 else 0) else 0 := by
  -- The existing high-temperature spin sum uses classical decidable equality.
  rw [Subsingleton.elim inst (fun a b : V => Classical.propDecidable (a = b))]
  let _ : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  have h := simonSpinWeight_sourceExpansion s d (replicaCoupling s d J c) 0
  simp only [Pi.zero_apply, simonChar_zero, Finset.prod_const_one, one_mul] at h
  rw [replicaMass, h, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    mul_comm _ ((2 : ℝ) ^ Fintype.card V), mul_assoc, simonSourceSum_zero_eq_sum_binary,
    Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun Q _ => ?_)
  by_cases hQ : binaryIncidence s d (binaryBit ∘ Q) = 0
  · rw [ite_eq_left hQ, ite_eq_left hQ, prod_cosh_eq_sum_even, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => replica_weight_compatible s d J c Q ω
  · rw [ite_eq_right hQ, ite_eq_right hQ, mul_zero]

omit [DecidableEq V] in
private theorem sheetPairWeight_eq_fkSpinWeight_xor (J : E → ℝ) (p : E → Bool)
    (x c : SpinConfig V) :
    sheetPairWeight s d J p 0 0 x (exteriorSpinXor c x) =
      fkSpinWeight s d (replicaCoupling s d (sheetSign (fun e => p e && c (s e)) * J) c) x := by
  simp only [sheetPairWeight, Pi.zero_apply, add_zero, sub_zero, zero_mul,
    Finset.sum_const_zero, fkSpinWeight, ← Real.exp_sum]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  cases he : p e <;> cases hi : c (s e) <;> cases hj : c (d e) <;>
    simp [exteriorSpinXor, replicaCoupling, sheetSign, he, hi, hj, spin_not] <;> ring

/-- On each crossed edge only the disagreement color changes the sign. -/
theorem sheetPartition_eq_sum_replicaMass (J : E → ℝ) (p : E → Bool) :
    sheetPartition s d J p 0 0 =
      ∑ c, replicaMass s d (sheetSign (fun e => p e && c (s e)) * J) c := by
  symm
  simp only [sheetPartition, replicaMass]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hi : Function.Involutive (fun c => exteriorSpinXor c x) :=
    fun c => ((exterior_spin_xor_relation _ c x).mpr rfl).symm
  exact Fintype.sum_equiv (hi.toPerm _) _ _ fun c =>
    (sheetPairWeight_eq_fkSpinWeight_xor s d J p x c).symm

end TFIMCKG
