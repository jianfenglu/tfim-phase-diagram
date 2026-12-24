module

public import TFIMCKG.NewResults.Glue.Road

/-!
# First entrance to a rod and recovery from a crossing

Appendix J.7.2–3, pp. 132–133 L5238–5250. The incoming bridge has
a prefix avoiding the chosen rod. For recovery, only the contact
vertex of the crossing is allowed in the route from the source.
-/

@[expose] public section
namespace TFIMCKG.Glue

variable {E V R : Type} (s d : E → V) (π : V → R) (U : E → Bool)
  (A C : Set V)

/-- Some route from A can meet C for the first time on the rod at z.
The contact itself may be its starting vertex. -/
def firstTouch (z : R) : Prop :=
  ∃ x ∈ A, ∃ y ∈ C, π y = z ∧ Via s d U (Cᶜ ∪ {y}) x y

variable {s d π U A C} {x y : V} {z z' : R}

/-- Stop at the first label entering the prescribed rod. -/
theorem first_entrance (hx : π x ≠ z) (hy : π y = z)
    (hc : fkIntrinsicConnected s d U x y) :
    ∃ e u v, Via s d U {t | π t ≠ z} x u ∧ Step s d U u v e ∧ π v = z := by
  obtain ⟨e,u,v,hu,he,_,hv⟩ :=
    (Via.univ_iff.mpr hc).first (H := {t | π t ≠ z}) hx (not_not.mpr hy)
  exact ⟨e,u,v,hu.mono (fun _ h => h.2),he,not_not.mp hv⟩

/-- A connection supplies a first contact, even if A and C overlap. -/
theorem exists_firstTouch (π : V → R) (h : PortConnection s d A C U) :
    ∃ z, firstTouch s d π U A C z := by
  obtain ⟨x,hx,y,hy,hc⟩ := h
  by_cases hxc : x ∈ C
  · exact ⟨π x,x,hx,x,hxc,rfl,Via.refl (Or.inr rfl)⟩
  obtain ⟨e,u,v,hu,he,_,hv⟩ :=
    (Via.univ_iff.mpr hc).first (H := Cᶜ) hxc (not_not.mpr hy)
  have hp : Via s d U (Cᶜ ∪ {v}) x u := hu.mono fun _ ht => Or.inl ht.2
  exact ⟨π v,x,hx,v,not_not.mp hv,rfl,hp.trans (he.via hp.right (Or.inr rfl))⟩

/-- If C contains the whole rod at z and deleting it separates A from
the rest of C, every possible first contact projects to z. -/
theorem firstTouch_eq (h : firstTouch s d π U A C z')
    (hz : ∀ y, π y = z → y ∈ C)
    (havoid : ∀ x ∈ A, ∀ y ∈ C, π y ≠ z → ¬ Via s d U {v | π v ≠ z} x y) :
    z' = z := by
  obtain ⟨x,hx,y,hy,rfl,hp⟩ := h
  by_contra hn
  refine havoid x hx y hy hn (hp.mono ?_)
  intro v hv
  rcases hv with hv | hv
  · exact fun he => hv (hz v he)
  exact (Set.mem_singleton_iff.mp hv).symm ▸ hn

end TFIMCKG.Glue
