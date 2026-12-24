module

public import TFIMCKG.NewResults.Wire.Escape

/-!
# Three exits from a wired encounter box

Appendix J.9.3, p. 140, L5389. Keep the inside endpoints of actual
crossing edges as leaves. After wiring, each leaf is reached from
the box by retaining the suffix after the last departure. Deleting
the box still separates all three leaves.
-/

@[expose] public section
namespace TFIMCKG.Wire
open Glue

variable {V E : Type}

/-- A connected box with three exits that separate when the box is deleted. -/
def Fork (s d : E → V) (W : E → Bool) (D H : Set V) : Prop :=
  Solid s d W D ∧ ∃ a ∈ D, ∃ u v : Fin 3 → V,
    (∀ i, Via s d W H a (u i) ∧ (∃ e, Step s d W (u i) (v i) e) ∧ v i ∉ H) ∧
    Pairwise (fun i j => ¬ Via s d W (H \ D) (u i) (u j))

/-- Wiring a box met by three distinct escaping components creates an encounter. -/
theorem fork_of_several {s d : E → V} {U W : E → Bool} {D H : Set V}
    (hsub : D ⊆ H) (hdeep : ∀ x ∈ D, ∀ y e, Step s d U x y e → y ∈ H)
    (h : Several s d U D H 3) (ha : Agree s d U W D) (hw : Solid s d W D) :
    Fork s d W D H := by
  obtain ⟨x,hx,hsep⟩ := h
  choose e u v hp he hv using fun i => (hx i).2.first (hsub (hx i).1)
  refine ⟨hw,x 0,(hx 0).1,u,v,fun i => ?_,fun i j hij hpath => ?_⟩
  · have hu : u i ∉ D := fun h => hv i (hdeep _ h _ _ (he i))
    obtain ⟨f,p,q,hp',hf,hq⟩ := (hp i).last (hx i).1 hu
    have h₁ := (hw _ (hx 0).1 _ hp'.2).mono hsub
    have h₂ := (ha.step hf hq.left.2).via hp'.1 hq.left.1
    have h₃ := (ha.via hq).mono Set.sdiff_subset
    exact ⟨(h₁.trans h₂).trans h₃, ⟨e i,ha.step (he i) (fun t => hv i (hsub t))⟩, hv i⟩
  exact hsep hij (((hp i).trans ((ha.symm.via hpath).mono Set.sdiff_subset)).trans (hp j).symm)

end TFIMCKG.Wire
