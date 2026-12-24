module
public import TFIMCKG.DisorderedRosterDeadlines
/-! Build the material time windows from a fixed sweep: a slot is
pending exactly when it is a root or has been born at an earlier
scheduled parent, and its own scheduled time has not passed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {A : Type*} {b : ℕ}

def disorderedRosterPending (schedule : ℕ→Option (A×(Fin b↪A))) (root : A→Prop)
    (t : ℕ) (u : A) : Prop :=
  (root u ∨ ∃ i<t, ∃ a e,schedule i=some (a,e) ∧ ∃ j,e j=u) ∧
  ∀ i<t, ∀ a e,schedule i=some (a,e) → a≠u

theorem disorderedRosterWindows_of_unique_parent
    (schedule : ℕ→Option (A×(Fin b↪A))) (root : A→Prop)
    (hChildRoot : ∀ t a e,schedule t=some (a,e) → ∀ j,¬root (e j))
    (hParent : ∀ t t' a a' e e',schedule t=some (a,e) → schedule t'=some (a',e') →
      ∀ j j', e j=e' j' → t=t')
    (hOrder : ∀ t t' a a' e e',schedule t=some (a,e) → schedule t'=some (a',e') →
      ∀ j, e j=a' → t<t') :
    DisorderedRosterWindows schedule (disorderedRosterPending schedule root) := by
  have hAdvanceOpen (t : ℕ) (u : A)
      (h : root u ∨ ∃ i<t, ∃ a e,schedule i=some (a,e)∧∃ j,e j=u) :
      root u ∨ ∃ i<t+1, ∃ a e,schedule i=some (a,e)∧∃ j,e j=u := by
    rcases h with hr|⟨i,hi,a,e,he,j,hj⟩
    · exact Or.inl hr
    · exact Or.inr ⟨i,by omega,a,e,he,j,hj⟩
  constructor
  · intro t hn u hu
    refine ⟨hAdvanceOpen t u hu.1,?_⟩
    intro i hi a e h
    by_cases hEq : i=t
    · subst i; rw [hn] at h; contradiction
    · exact hu.2 i (by omega) a e h
  · intro t a e ht
    refine ⟨?_,?_,?_⟩
    · intro j h
      rcases h.1 with h0|⟨i,hi,a',e',ht',j',he⟩
      · exact hChildRoot t a e ht j h0
      · have := hParent t i a a' e e' ht ht' j j' he.symm
        omega
    · intro j
      refine ⟨Or.inr ⟨t,Nat.lt_succ_self _,a,e,ht,j,rfl⟩,?_⟩
      intro i hi a' e' ht' h
      have := hOrder t i a a' e e' ht ht' j h.symm
      omega
    · intro k hk h
      refine ⟨hAdvanceOpen t k h.1,?_⟩
      intro i hi a' e' ht'
      by_cases heq : i=t
      · subst i
        rw [ht] at ht'
        have he : a=a' := congrArg Prod.fst (Option.some.inj ht')
        exact he ▸ Ne.symm hk
      · exact h.2 i (by omega) a' e' ht'

theorem disorderedRosterPending_roots (schedule : ℕ→Option (A×(Fin b↪A)))
    (root : A→Prop) (a : A) :
    disorderedRosterPending schedule root 0 a ↔ root a := by
  simp [disorderedRosterPending]

end TFIMCKG
