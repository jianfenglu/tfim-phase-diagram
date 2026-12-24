module

public import TFIMCKG.NewResults.Charge.Detect
public import TFIMCKG.NewResults.Charge.Pool

/-!
# Switching a prescribed seam on a fixed support

Appendix J.5, p. 129, L5151–5159. At fixed aggregate parity Q and
support U the first allocation is a binary cycle in U. Moving the
second seam while leaving the first fixed amounts to finding a cycle
whose restrictions are zero and Q, respectively. Translation by
this cycle preserves every allocation weight, including zeros.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V)

/-- A cycle in the support can carry all B marks without touching A. -/
def SeamMovable (A B : Set E) (Q U : E → Bool) : Prop :=
  ∃ T : E → Bool, binaryIncidence s d (binaryBit ∘ T) = 0 ∧ T ≤ U ∧
    (∀ e ∈ A, T e = false) ∧ (∀ e ∈ B, T e = Q e)

theorem allocationWeight_xor {U T : E → Bool}
    (hT : binaryIncidence s d (binaryBit ∘ T) = 0) (ht : T ≤ U) (P : E → Bool) :
    allocationWeight s d U (exteriorSpinXor P T) = allocationWeight s d U P := by
  rw [allocationWeight,allocationWeight,binaryIncidence_xor,hT,add_zero]
  split
  · refine Finset.prod_congr rfl fun e _ => ?_
    by_cases h : U e = true
    · rw [ite_eq_left h,ite_eq_left h]
    have he := (show ∀ a b : Bool, a ≤ b → b ≠ true → a = false by decide) _ _ (ht e) h
    simp [exteriorSpinXor,he]
  rfl

theorem sum_allocationWeight_switch {Q U : E → Bool}
    (hQ : binaryIncidence s d (binaryBit ∘ Q) = 0) (hu : Q ≤ U) (A B : Set E) :
    (∑ P, allocationWeight s d U P *
      (if (∀ e ∈ A ∪ B, P e = Q e) ∧ SeamMovable s d A B Q U then 1 else 0)) =
      ∑ P, allocationWeight s d U P *
        (if (∀ e ∈ A, P e = Q e) ∧ (∀ e ∈ B, P e = false) then 1 else 0) := by
  by_cases ht : SeamMovable s d A B Q U
  · obtain ⟨T,hT,hTU,hA,hB⟩ := id ht
    have hi : Function.Involutive (fun P => exteriorSpinXor P T) :=
      fun P => ((exterior_spin_xor_relation _ P T).mpr rfl).symm
    refine Fintype.sum_equiv (hi.toPerm _) _ _ fun P => ?_
    rw [show (hi.toPerm _) P = exteriorSpinXor P T from rfl,
      allocationWeight_xor s d hT hTU]
    simp only [and_iff_left ht]
    have he : (∀ e ∈ A ∪ B, P e = Q e) ↔
        (∀ e ∈ A, exteriorSpinXor P T e = Q e) ∧
        (∀ e ∈ B, exteriorSpinXor P T e = false) := by
      constructor
      · intro hp
        exact ⟨fun e h => by simp [exteriorSpinXor,hA e h,hp e (Or.inl h)],
          fun e h => by simp [exteriorSpinXor,hB e h,hp e (Or.inr h)]⟩
      rintro ⟨ha,hb⟩ e (h|h)
      · simpa only [exteriorSpinXor,hA e h,Bool.xor_false] using ha e h
      simpa [exteriorSpinXor,hB e h] using hb e h
    simp only [he]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [ite_eq_right (fun h => ht h.2),mul_zero]
  split
  next h =>
    by_cases hP : allocationWeight s d U P = 0
    · rw [hP,zero_mul]
    obtain ⟨hp,hpu⟩ := (allocationWeight_pos_iff s d).mp
      ((allocationWeight_nonneg s d U P).lt_of_ne (Ne.symm hP))
    exfalso
    apply ht
    refine ⟨exteriorSpinXor P Q,by rw [binaryIncidence_xor,hp,hQ,zero_add],?_,
      fun e he => by simp [exteriorSpinXor,h.1 e he],
      fun e he => by simp [exteriorSpinXor,h.2 e he]⟩
    exact fun e => (show ∀ a b c : Bool, a ≤ c → b ≤ c → (a ^^ b) ≤ c by decide)
      _ _ _ (hpu e) (hu e)
  rw [mul_zero]

end TFIMCKG
