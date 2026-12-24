module
public import TFIMCKG.OrderedAnnulusUniformTrial

/-! Physical tests keep their true support after partitioning the
variable set into physical edges and extra fixed wire edges. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

private def orderedFKClassicalUpdate {E : Type*} (a : E → Bool) (e : E) (c : Bool) : E → Bool :=
  @Function.update _ _ (fun x y => Classical.propDecidable (x=y)) a e c

private theorem orderedFKClassicalUpdate_self {E : Type*} (a : E → Bool) (e : E) (c : Bool) :
    orderedFKClassicalUpdate a e c e=c := Function.update_self _ _ _

private theorem orderedFKClassicalUpdate_other {E : Type*} (a : E → Bool) (e f : E) (c : Bool)
    (h : f≠e) : orderedFKClassicalUpdate a e c f=a f := Function.update_of_ne h _ _

theorem orderedFKWireContext_unread {E G : Type*} (e : E) :
    orderedFKDoesNotRead (fun a : E ⊕ G → Bool => ∀ f : G, a (.inr f)=true) (.inl e) := by
  intro a c
  change (∀ f : G, orderedFKClassicalUpdate a (.inl e) c (.inr f)=true) ↔ ∀ f : G,a (.inr f)=true
  simp only [orderedFKClassicalUpdate_other a _ _ c Sum.inr_ne_inl]

theorem orderedFKWirePhysical_unread {E G : Type*}
    (P : (E → Bool) → Prop) (e : E) (hP : orderedFKDoesNotRead P e) :
    orderedFKDoesNotRead (fun a : E ⊕ G → Bool => P (a ∘ Sum.inl)) (.inl e) := by
  intro a c
  change P (orderedFKClassicalUpdate a (.inl e) c ∘ Sum.inl) ↔ P (a ∘ Sum.inl)
  have h : orderedFKClassicalUpdate a (.inl e) c ∘ Sum.inl = orderedFKClassicalUpdate (a ∘ Sum.inl) e c := by
    funext f
    by_cases hfe : f=e
    · subst f
      simp only [Function.comp_apply,orderedFKClassicalUpdate_self]
    · simp only [Function.comp_apply,orderedFKClassicalUpdate_other a (.inl e) (.inl f) c (fun hh => hfe (Sum.inl.inj hh)),
        orderedFKClassicalUpdate_other (a ∘ Sum.inl) e f c hfe]
  rw [h]
  exact hP (a ∘ Sum.inl) c

theorem orderedFKWirePhysical_support {E G : Type*}
    (S : Finset E) (P : (E → Bool) → Prop) (hP : orderedFKEventSupport S P) :
    orderedFKEventSupport (S.map (Function.Embedding.inl (β:=G)))
      (fun a : E ⊕ G → Bool => P (a ∘ Sum.inl)) := by
  intro f hf
  rcases f with e|g
  · apply orderedFKWirePhysical_unread
    exact hP e (fun h => hf (Finset.mem_map.mpr ⟨e,h,rfl⟩))
  · intro a c
    change P (orderedFKClassicalUpdate a (.inr g) c ∘ Sum.inl) ↔ P (a ∘ Sum.inl)
    have h : orderedFKClassicalUpdate a (.inr g) c ∘ Sum.inl = a ∘ Sum.inl := by
      funext e
      exact orderedFKClassicalUpdate_other a _ _ c Sum.inl_ne_inr
    rw [h]

end TFIMCKG
