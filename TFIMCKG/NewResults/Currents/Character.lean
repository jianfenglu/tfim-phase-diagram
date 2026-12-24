module

public import TFIMCKG.NewResults.Currents.Support
public import TFIMCKG.CriticalSimonExpansion
import TFIMCKG.ExteriorWeylBasis

/-!
# Characters of the odd edge set

Appendix I.2.1, p. 108, L4542–4550. A sign change of the couplings
records the total charge of the odd edges. A sign change restricted to
one color records the charge on a union of support components. Summing
the latter character over compatible colors tests component neutrality.
-/

public section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V)

/-- The flow of the high-temperature expansion counts the same two
endpoints per edge as binary incidence, including on loops. -/
theorem binaryIncidence_eq_simonFlow (f : E → ZMod 2) :
    binaryIncidence s d f = simonFlow s d f := by
  funext v
  simp only [binaryIncidence_apply, Finset.sum_filter, simonFlow, simonPair,
    Pi.add_apply, simonDelta, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]

/-- The odd part of the weight picks up one sign per twisted odd edge. -/
theorem parityWeight_sheetSign_mul (J : E → ℝ) (Q t : E → Bool) :
    parityWeight (sheetSign t * J) Q =
      simonChar false (seamCharge Q t) * parityWeight J Q := by
  rw [seamCharge, simonChar_sum, parityWeight, parityWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  cases Q e <;> cases ht : t e <;>
    simp [ht, sheetSign, simonChar_zero, simonChar_one, spin, Real.tanh_neg]

/-- The even mark on an edge is insensitive to the sign of its coupling. -/
theorem prod_cosh_sub_one_sheetSign_mul (J : E → ℝ) (ω t : E → Bool) :
    (∏ e, if ω e then Real.cosh (2 * (sheetSign t * J) e) - 1 else 1) =
      ∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1 := by
  refine Finset.prod_congr rfl fun e _ => ?_
  cases ht : t e <;> simp [sheetSign, ht, Real.cosh_neg]

theorem binaryBit_and (a b : Bool) : binaryBit (a && b) = binaryBit a * binaryBit b := by
  cases a <;> cases b <;> decide

variable [Fintype V] [DecidableEq V]

/-- A compatible coloring with nonzero charge reverses the sign of the
summand by XOR. If none exists, every cluster contributes two choices. -/
theorem sum_simonChar_supportNeutral (Q ω p : E → Bool) :
    (∑ c : SpinConfig V, if fkColorCompatible s d (Q ⊔ ω) c then
        simonChar false (seamCharge Q (fun e => p e && c (s e))) else 0) =
      if supportNeutral s d Q ω p then
        (2 : ℝ) ^ Fintype.card (Quotient (fkClusterSetoid s d (Q ⊔ ω))) else 0 := by
  simp only [seamCharge, binaryBit_and, ← mul_assoc]
  let A := fkColorCompatible s d (Q ⊔ ω)
  let L (c : SpinConfig V) := ∑ e, binaryBit (Q e) * binaryBit (p e) * binaryBit (c (s e))
  let F (c : SpinConfig V) := if A c then simonChar false (L c) else 0
  change (∑ c, F c) = _
  split
  next h =>
    have hf (c) : F c = if A c then 1 else 0 := by
      by_cases hc : A c
      · simp only [F, ite_eq_left hc, show L c = 0 from h c hc, simonChar_zero]
      · simp only [F, ite_eq_right hc]
    simp_rw [hf]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
      Fintype.card_congr (fkClusterColorEquiv s d (Q ⊔ ω)), Fintype.card_fun, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat]
  next h =>
    unfold supportNeutral at h
    push Not at h
    obtain ⟨a, ha, hn⟩ := h
    have hi : Function.Involutive (fun c => exteriorSpinXor c a) :=
      fun c => ((exterior_spin_xor_relation _ c a).mpr rfl).symm
    have hA (c : SpinConfig V) : A (exteriorSpinXor c a) ↔ A c := by
      refine forall_congr' fun e => forall_congr' fun he => ?_
      simp only [exteriorSpinXor, ha e he, Bool.xor_left_inj]
    have hL (c : SpinConfig V) : L (exteriorSpinXor c a) = L c + L a := by
      simp only [L, exteriorSpinXor, binaryBit_xor, mul_add, Finset.sum_add_distrib]
    have hneg : simonChar false (L a) = -1 := ite_eq_right hn
    have hf (c) : -F c = F (exteriorSpinXor c a) := by
      simp only [F, hA, hL, simonChar_add, hneg, mul_neg_one]
      split
      · rfl
      · exact neg_zero
    apply eq_zero_of_neg_eq
    rw [← Finset.sum_neg_distrib]
    simp_rw [hf]
    exact Equiv.sum_comp (hi.toPerm _) F

end TFIMCKG
