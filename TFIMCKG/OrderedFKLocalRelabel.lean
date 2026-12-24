module
public import TFIMCKG.OrderedAnnulusUniformTrial

/-! Edge relabeling preserves exact FK mass and weighted probability.
No normalized edge observations are altered. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {E F V : Type*} [Fintype E] [Fintype F] [Fintype V]

theorem orderedFKMarginal_relabel (f : E ≃ F) (s d : F → V) (J : F → ℝ)
    (a : F → Bool) :
    fkFreeBondMarginal (s ∘ f) (d ∘ f) (J ∘ f) (a ∘ f) = fkFreeBondMarginal s d J a := by
  have hW : fkBondWeight (J ∘ f) (a ∘ f) = fkBondWeight J a := by
    unfold fkBondWeight
    apply Fintype.prod_equiv f
    intro e
    rfl
  have hC (z : V → Bool) : fkColorCompatible (s ∘ f) (d ∘ f) (a ∘ f) z ↔
      fkColorCompatible s d a z := by
    constructor
    · intro h e he
      obtain ⟨e',rfl⟩ := f.surjective e
      exact h e' he
    · intro h e he
      exact h (f e) he
  unfold fkFreeBondMarginal
  apply Finset.sum_congr rfl
  intro z _
  unfold fkJointWeight
  rw [hW,propext (hC z)]

theorem orderedFKEventMass_relabel (f : E ≃ F) (s d : F → V) (J : F → ℝ)
    (A : (F → Bool) → Prop) :
    orderedFKEventMass (s ∘ f) (d ∘ f) (J ∘ f) (fun a => A (a ∘ f.symm)) =
      orderedFKEventMass s d J A := by
  let e : (E → Bool) ≃ (F → Bool) :=
    ⟨fun a => a ∘ f.symm,fun a => a ∘ f,
      fun a => funext (fun i => congrArg a (f.symm_apply_apply i)),
      fun a => funext (fun i => congrArg a (f.apply_symm_apply i))⟩
  unfold orderedFKEventMass
  apply Fintype.sum_equiv e
  intro a
  have ha : (a ∘ f.symm) ∘ f = a := e.symm_apply_apply a
  have hw := orderedFKMarginal_relabel f s d J (a ∘ f.symm)
  rw [ha] at hw
  have he : e a = a ∘ f.symm := rfl
  rw [he]
  by_cases h : A (a ∘ f.symm) <;> simp [h,hw]

end TFIMCKG
