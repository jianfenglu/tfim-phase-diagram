module

public import TFIMCKG.NewResults.Lift.Select
public import TFIMCKG.NewResults.Charge.Root

/-!
# A representative supported on at most two nonzero components

Appendix J.10.3, L5496–5504. For the allocated first graph, keep
one component of class (1,0) if present. Otherwise select one of
each of the other two nonzero classes. Only the selected components
are needed for the contact argument.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

private theorem one_or_two {I : Type} [Fintype I] (a b : I → ZMod 2)
    (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 0) :
    (∃ i, a i = 1 ∧ b i = 0) ∨
      ∃ i j, a i = 1 ∧ b i = 1 ∧ a j = 0 ∧ b j = 1 := by
  by_cases h : ∃ i, a i = 1 ∧ b i = 0
  · exact Or.inl h
  right
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ha.trans_ne one_ne_zero)
  have hx := (simonBit_eq_zero_or_one _).resolve_left hi
  have hy := (simonBit_eq_zero_or_one (b i)).resolve_left (fun he => h ⟨i,hx,he⟩)
  have hne : ∑ j, (a j + b j) ≠ 0 := by rw [Finset.sum_add_distrib,ha,hb,add_zero]; exact one_ne_zero
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨i,j,hx,hy,?_⟩
  have he : ¬(a j = 1 ∧ b j = 0) := fun h' => h ⟨j,h'⟩
  exact (show ∀ x y : ZMod 2, x+y ≠ 0 → ¬(x = 1 ∧ y = 0) → x = 0 ∧ y = 1 by decide)
    _ _ hj he

variable {V E : Type} [Fintype E] [Fintype V]
  (s d : E → V) (p q P : E → Bool)

/-- The component carries at least one nonzero bit on this labeling. -/
def carriesLift (x : SpinConfig V) (i : OddPart s d P) : Prop :=
  partCharge s d P (liftedSeam s p x) i ≠ 0 ∨ partCharge s d P q i ≠ 0

omit [Fintype E] [Fintype V] in
private theorem part_le (i : OddPart s d P) : partEdges s d P i ≤ P := by
  intro e
  unfold partEdges
  split <;> simp

theorem two_lifted_parts {x : SpinConfig V} (hP : binaryIncidence s d (binaryBit ∘ P) = 0)
    (ha : seamCharge P (liftedSeam s p x) = 1) (hb : seamCharge P q = 0) :
    ∃ (i j : OddPart s d P) (Q : E → Bool),
      carriesLift s d p q P x i ∧ carriesLift s d p q P x j ∧ Q ≤ P ∧
      binaryIncidence s d (binaryBit ∘ Q) = 0 ∧
      seamCharge Q (liftedSeam s p x) = 1 ∧ seamCharge Q q = 0 ∧
      ∀ e, Q e = true → oddPart s d P (s e) = i ∨ oddPart s d P (s e) = j := by
  obtain h|h := one_or_two _ _ ((partCharge_total s d P _).trans ha)
    ((partCharge_total s d P _).trans hb)
  · obtain ⟨i,hi,hj⟩ := h
    have hc : carriesLift s d p q P x i := Or.inl (hi.trans_ne one_ne_zero)
    exact ⟨i,i,_,hc,hc,part_le s d P i,partEdges_cycle s d P hP i,
      hi,hj,fun _ he => Or.inl (partEdges_eq_true s d P he).1⟩
  obtain ⟨i,j,hi,h₁,hj,h₂⟩ := h
  let Q := exteriorSpinXor (partEdges s d P i) (partEdges s d P j)
  have hh (e) (he : Q e = true) :
      partEdges s d P i e = true ∨ partEdges s d P j e = true :=
    (show ∀ a b : Bool, (a ^^ b) = true → a = true ∨ b = true by decide) _ _ he
  refine ⟨i,j,Q,Or.inl (hi.trans_ne one_ne_zero),Or.inr (h₂.trans_ne one_ne_zero),?_,?_,?_,?_,?_⟩
  · intro e
    rw [Bool.le_iff_imp]
    exact fun he => (hh e he).elim (Bool.le_iff_imp.mp (part_le s d P i e))
      (Bool.le_iff_imp.mp (part_le s d P j e))
  · rw [binaryIncidence_xor,partEdges_cycle s d P hP,partEdges_cycle s d P hP,zero_add]
  · unfold partCharge at hi hj
    rw [seamCharge_xor_left,hi,hj,add_zero]
  · unfold partCharge at h₁ h₂
    rw [seamCharge_xor_left,h₁,h₂]
    decide
  · exact fun e he => (hh e he).imp (fun h' => (partEdges_eq_true s d P h').1)
      (fun h' => (partEdges_eq_true s d P h').1)

end TFIMCKG
