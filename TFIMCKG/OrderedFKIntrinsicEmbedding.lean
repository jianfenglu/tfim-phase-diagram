module
public import TFIMCKG.OrderedGhostStripTransport

/-! A genuine induced embedding of the active physical graph preserves
actual connectivity. Outside labels or differently wired dummy
columns cannot be used as a path shortcut. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V W E F : Type*}

theorem orderedIntrinsicConnected_embedding (ev : V ↪ W) (ee : E ↪ F)
    (s d : E → V) (s' d' : F → W) (a : E → Bool) (b : F → Bool)
    (he : ∀ e, ev (s e) = s' (ee e) ∧ ev (d e) = d' (ee e))
    (hab : ∀ e, a e = b (ee e))
    (hOutside : ∀ e, b e = true → ((∃ x, ev x = s' e) ∨ (∃ x, ev x = d' e)) → ∃ q, ee q = e)
    (x y : V) :
    fkIntrinsicConnected s d a x y ↔ fkIntrinsicConnected s' d' b (ev x) (ev y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | rel x y hx =>
      obtain ⟨e,h,rfl,rfl⟩ := hx
      exact Relation.EqvGen.rel _ _ ⟨ee e,(hab e).symm.trans h,(he e).1.symm,(he e).2.symm⟩
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    let P (p : W) : Prop := ∃ q, ev q = p
    have huv {u v : W} (h : fkIntrinsicConnected s' d' b u v) :
        (P u ↔ P v) ∧ ∀ p q, ev p = u → ev q = v → fkIntrinsicConnected s d a p q := by
      induction h with
      | refl u =>
        refine ⟨Iff.rfl,?_⟩
        intro p q hp hq
        obtain rfl := ev.injective (hp.trans hq.symm)
        exact Relation.EqvGen.refl _
      | rel u v h =>
        obtain ⟨e,he0,rfl,rfl⟩ := h
        by_cases hr : P (s' e) ∨ P (d' e)
        · obtain ⟨f,rfl⟩ := hOutside e he0 hr
          refine ⟨iff_of_true ⟨s f,(he f).1⟩ ⟨d f,(he f).2⟩,?_⟩
          intro p q hp hq
          exact Relation.EqvGen.rel _ _ ⟨f,(hab f).trans he0,
            ev.injective ((he f).1.trans hp.symm),ev.injective ((he f).2.trans hq.symm)⟩
        · exact ⟨iff_of_false (fun h => hr (.inl h)) (fun h => hr (.inr h)),
            fun p _ hp _ => False.elim (hr (.inl ⟨p,hp⟩))⟩
      | symm u v _ ih =>
        exact ⟨ih.1.symm,fun p q hp hq => Relation.EqvGen.symm _ _ (ih.2 q p hq hp)⟩
      | trans u v w _ _ ih₁ ih₂ =>
        refine ⟨ih₁.1.trans ih₂.1,?_⟩
        intro p q hp hq
        obtain ⟨z,hz⟩ := ih₁.1.mp ⟨p,hp⟩
        exact Relation.EqvGen.trans _ _ _ (ih₁.2 p z hp hz) (ih₂.2 z q hz hq)
    exact (huv h).2 x y rfl rfl

end TFIMCKG
