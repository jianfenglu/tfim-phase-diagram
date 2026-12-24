module
public import TFIMCKG.OrderedAnnulusAmbientAttachment

/-! Convert the ambient p3 failure product into one local attachment
test. Its support is the union of the actual constituent patches,
and its success carries a witness of the realized parent. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
variable {I E V : Type*} [Fintype E] [Fintype V]

def orderedAnnulusAttachSuccess (T : Finset I) (B : I → (E → Bool) → Prop)
    (a : E → Bool) : Prop := ∃ i∈T, B i a

theorem orderedAnnulus_fk_partition_by_success
    (s d : E → V) (J : E → ℝ) (A B : (E → Bool) → Prop) :
    orderedFKEventMass s d J A =
      orderedFKEventMass s d J (fun ω => A ω ∧ B ω) +
      orderedFKEventMass s d J (fun ω => A ω ∧ ¬B ω) := by
  unfold orderedFKEventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hA : A w <;> by_cases hB : B w <;> simp [hA,hB]

theorem orderedAnnulusAttach_trial_of_failure
    (s d : E → V) (J : E → ℝ) (T : Finset I) (S : I → Finset E)
    (B : I → (E → Bool) → Prop) (q : ℝ)
    (hFail : ∀ A : (E → Bool) → Prop, (∀ i∈T, ∀ f∈S i, orderedFKDoesNotRead A f) →
      orderedFKEventMass s d J (fun a => A a ∧ ∀ i∈T, ¬ B i a) ≤
        q*orderedFKEventMass s d J A) :
    orderedFKUniformTrial s d J (T.biUnion S) (orderedAnnulusAttachSuccess T B) (1-q) := by
  intro A hA
  have h := hFail A (fun i hi f hf => hA f (Finset.mem_biUnion.mpr ⟨i,hi,hf⟩))
  have hEq : (fun a => A a ∧ ∀ i∈T, ¬ B i a) =
      (fun a => A a ∧ ¬orderedAnnulusAttachSuccess T B a) := by
    funext a
    apply propext
    simp only [orderedAnnulusAttachSuccess,not_exists,not_and,imp_not_comm]
  rw [hEq] at h
  have hh := orderedAnnulus_fk_partition_by_success s d J A (orderedAnnulusAttachSuccess T B)
  rw [sub_mul,one_mul]
  linarith only [h,hh]

end TFIMCKG
