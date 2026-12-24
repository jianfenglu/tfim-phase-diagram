module

public import TFIMCKG.NewResults.Glue.Road

/-!
# Ordering the exits of a vertical interval

Appendix J.7.2, L5236–5240. One fixed injective rank together with
one bit at the current rod selects a unique next physical vertex.
At a refreshed rod only two exits compete, so the two opposite
orders suffice. Every site retains its own time coordinates.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Glue
open scoped Classical

variable {V E R : Type}

def First (rank : V → ℕ) (b : Bool) (P : V → Prop) (x : V) : Prop :=
  P x ∧ ∀ y, P y → if b then rank y ≤ rank x else rank x ≤ rank y

variable {rank : V → ℕ} {P Q : V → Prop} {b : Bool} {x y : V}

theorem First.unique (h : First rank b P x) (k : First rank b P y)
    (hr : Function.Injective rank) : x = y := by
  have hx := h.2 _ k.1
  have hy := k.2 _ h.1
  apply hr
  cases b
  · exact le_antisymm hx hy
  exact le_antisymm hy hx

theorem First.exists [Fintype V] (rank : V → ℕ) (b : Bool) (h : ∃ v, P v) :
    ∃ x, First rank b P x := by
  cases b
  · obtain ⟨v,hv,hm⟩ := Set.exists_min_image {v | P v} rank (Set.toFinite _) h
    exact ⟨v,hv,hm⟩
  obtain ⟨v,hv,hm⟩ := Set.exists_max_image {v | P v} rank (Set.toFinite _) h
  exact ⟨v,hv,hm⟩

theorem First.restrict (h : First rank b P x) (ha : Q x) (hs : ∀ y, Q y → P y) :
    First rank b Q x := ⟨ha,fun y hy => h.2 y (hs y hy)⟩

theorem First.two (rank : V → ℕ) (x y : V) :
    ∃ b, First rank b (fun u => u = x ∨ u = y) x := by
  rcases le_total (rank x) (rank y) with h|h
  · refine ⟨false,Or.inl rfl,?_⟩
    rintro _ (rfl|rfl)
    · exact le_rfl
    exact h
  refine ⟨true,Or.inl rfl,?_⟩
  rintro _ (rfl|rfl)
  · exact le_rfl
  exact h

variable (s d : E → V) (π : V → R) (U : E → Bool) (D : Set V) (x : V)

/-- Work inside the remaining part of the rod containing x. -/
def interval : Set V := {u | Via s d U (D ∩ {v | π v = π x}) x u}

/-- A bridge from this interval to a remaining vertex from which
the target can be reached without returning to the interval. -/
def next (Y : Set V) (y : V) :=
  (∃ e u, u ∈ interval s d π U D x ∧ Step s d U u y e) ∧
    To s d U (D \ interval s d π U D x) y Y

/-- Membership in a terminal depends only on the site. -/
def Rods (π : V → R) (Y : Set V) := ∀ ⦃x y⦄, x ∈ Y → π y = π x → y ∈ Y

variable {s d π U D x} {Y : Set V}

theorem mem_interval (hx : x ∈ D) : x ∈ interval s d π U D x :=
  Via.refl ⟨hx,rfl⟩

theorem interval_info (h : y ∈ interval s d π U D x) :
    y ∈ D ∧ π y = π x ∧ Via s d U D x y := by
  change Via _ _ _ _ _ _ at h
  exact ⟨h.right.1,h.right.2,h.mono Set.inter_subset_left⟩

theorem next.reach (h : next s d π U D x Y y) : To s d U D x Y := by
  obtain ⟨⟨e,u,hu,he⟩,v,hv,hp⟩ := h
  have hi := interval_info hu
  exact ⟨v,hv,(hi.2.2.trans (he.via hi.1 hp.left.1)).trans (hp.mono Set.sdiff_subset)⟩

theorem To.next (hc : To s d U D x Y) (hy : Rods π Y) (hx : x ∉ Y) :
    ∃ y, next s d π U D x Y y := by
  obtain ⟨w,hw,hc⟩ := hc
  have hn : w ∉ interval s d π U D x :=
    fun ha => hx (hy hw (interval_info ha).2.1.symm)
  obtain ⟨e,u,v,hu,he,ht⟩ := hc.last (mem_interval hc.left) hn
  exact ⟨v,⟨e,u,hu.2,he⟩,w,hw,ht⟩

end TFIMCKG.Glue
