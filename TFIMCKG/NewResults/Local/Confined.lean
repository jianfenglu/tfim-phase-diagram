module

public import TFIMCKG.NewResults.Charge.Counts

/-!
# Parity resampling inside a shell

Appendix J.9.4, L5400–5407. Certify confinement by a union of components
covering all donor ports. If two confined configurations agree outside
the donor, and neither contains an odd closed subgraph in the shell,
their total cut bits agree. This avoids sampling any auxiliary FK edges.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} (s d : E → V)

/-- A union of components in S contains both ends of every donor bond. -/
def donorConfined (D : Set E) (S : Set V) (Q : E → Bool) : Prop :=
  ∃ x : V → Bool, (∀ v, x v = true → v ∈ S) ∧
    (∀ e ∈ D, x (s e) = true ∧ x (d e) = true) ∧ fkColorCompatible s d Q x

/-- A physical parity subgraph with nonzero winding and both ends in the shell. -/
def shellOdd [Fintype E] (S : Set V) (p Q : E → Bool) : Prop :=
  ∃ P : E → Bool, P ≤ Q ∧ binaryIncidence s d (binaryBit ∘ P) = 0 ∧
    (∀ e, P e = true → s e ∈ S ∧ d e ∈ S) ∧ seamCharge P p ≠ 0

variable {s d} {D : Set E} {S : Set V} {p Q R : E → Bool}

theorem donorConfined.congr (hc : donorConfined s d D S Q)
    (h : ∀ e, s e ∈ S ∨ d e ∈ S → e ∉ D → R e = Q e) :
    donorConfined s d D S R := by
  obtain ⟨x,hx,hd,ht⟩ := hc
  refine ⟨x,hx,hd,fun e he => ?_⟩
  by_cases hD : e ∈ D
  · exact (hd e hD).1.trans (hd e hD).2.symm
  by_cases hs : s e ∈ S ∨ d e ∈ S
  · exact ht e ((h e hs hD).symm.trans he)
  have h₁ : x (s e) ≠ true := fun h' => hs (Or.inl (hx _ h'))
  have h₂ : x (d e) ≠ true := fun h' => hs (Or.inr (hx _ h'))
  exact (Bool.not_eq_true _ |>.mp h₁).trans (Bool.not_eq_true _ |>.mp h₂).symm

variable [Fintype V] [Fintype E]

private theorem charge_outside (hQ : binaryIncidence s d (binaryBit ∘ Q) = 0)
    (hn : ¬shellOdd s d S p Q) {x : V → Bool} (hx : ∀ v, x v = true → v ∈ S)
    (ht : fkColorCompatible s d Q x) :
    seamCharge Q p = ∑ e, if x (s e) then 0 else binaryBit (Q e) * binaryBit (p e) := by
  let a : OddPart s d Q → ZMod 2 := binaryBit ∘ fkClusterColorEquiv s d Q ⟨x,ht⟩
  have he : (∑ i, partCharge s d Q p i * a i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hz : partCharge s d Q p i = 0
    · rw [hz,zero_mul]
    have hi : a i = 0 := by
      by_contra hw
      refine hn ⟨partEdges s d Q i,?_,partEdges_cycle s d Q hQ i,?_,hz⟩
      · intro e
        unfold partEdges
        split <;> simp
      · intro e he
        have hh (v) (hv : oddPart s d Q v = i) : v ∈ S := by
          apply hx
          rw [← hv] at hw
          change binaryBit (x v) ≠ 0 at hw
          cases hx' : x v <;> simp [hx'] at hw ⊢
        exact ⟨hh _ (partEdges_eq_true s d Q he).1,hh _ (partEdges_eq_true s d Q he).2⟩
    rw [hi,mul_zero]
  rw [partCharge_sum] at he
  conv_lhs => rw [← add_zero (seamCharge Q p),← he]
  unfold seamCharge
  change (∑ e, binaryBit (Q e) * binaryBit (p e)) +
    (∑ e, binaryBit (Q e) * binaryBit (p e) * binaryBit (x (s e))) = _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases x (s e) <;> simp [ZModModule.add_self]

theorem donorConfined.charge_eq (hc : donorConfined s d D S Q)
    (h : ∀ e, e ∉ D → R e = Q e)
    (hQ : binaryIncidence s d (binaryBit ∘ Q) = 0)
    (hR : binaryIncidence s d (binaryBit ∘ R) = 0)
    (hn : ¬ shellOdd s d S p Q) (hn' : ¬ shellOdd s d S p R) :
    seamCharge Q p = seamCharge R p := by
  obtain ⟨x,hx,hd,ht⟩ := hc
  have hr : fkColorCompatible s d R x := by
    intro e he
    by_cases hD : e ∈ D
    · exact (hd e hD).1.trans (hd e hD).2.symm
    exact ht e ((h e hD).symm.trans he)
  rw [charge_outside hQ hn hx ht,charge_outside hR hn' hx hr]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hD : e ∈ D
  · simp [(hd e hD).1]
  rw [h e hD]

end TFIMCKG
