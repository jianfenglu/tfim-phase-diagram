module

public import TFIMCKG.NewResults.Glue.Route

/-!
# Reaching the old path after a local change

Appendix J.7.3, pp. 132–133, L5244–5250. A modified graph keeps every
label away from the site, opens the rod, and keeps a prescribed set of
incoming bridges. If each non-branch entrance still has an old suffix,
a path avoiding the old branch cannot acquire a new possibility of
reaching the terminal by entering the rod.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Glue
open scoped Classical

variable {E V R : Type} (s d : E → V) (π : V → R) (U W : E → Bool)
  (z : R) (G : Set E)

/-- This label joins the site z to a distinct site. -/
def incident (e : E) := (π (s e) = z ∧ π (d e) ≠ z) ∨ (π (d e) = z ∧ π (s e) ≠ z)

structure Patch : Prop where
  outside : ∀ e, π (s e) ≠ z → π (d e) ≠ z → W e = U e
  whole : ∀ x y, π x = z → π y = z → Via s d W {v | π v = z} x y
  kept : ∀ e, incident s d π z e → (W e = true ↔ e ∈ G)

/-- Off-site endpoint of a kept bridge. -/
def leads (e : E) (x : V) :=
  π x ≠ z ∧ ∃ y, π y = z ∧ Step s d U x y e

/-- Every kept bridge is present in the input. -/
def Good (G : Set E) := ∀ e ∈ G, U e = true ∧ incident s d π z e

variable {s d π U W z G} {x y u v a : V} {D Y : Set V} {e : E}

theorem leads.good (h : leads s d π U z e x) : U e = true ∧ incident s d π z e := by
  obtain ⟨hx,y,hy,he,⟨h,k⟩|⟨h,k⟩⟩ := h
  · exact ⟨he,Or.inr ⟨k ▸ hy,h ▸ hx⟩⟩
  exact ⟨he,Or.inl ⟨k ▸ hy,h ▸ hx⟩⟩

theorem leads.unique (h : leads s d π U z e x) (h' : leads s d π W z e u) :
    x = u := by
  obtain ⟨hx,y,hy,_,he⟩ := h
  obtain ⟨hu,v,hv,_,he'⟩ := h'
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases he' with ⟨h,k⟩ | ⟨h,k⟩ <;> grind

theorem Patch.off (h : Patch s d π U W z G) (hd : ∀ v ∈ D, π v ≠ z) :
    Via s d U D x y ↔ Via s d W D x y :=
  ⟨fun ht => ht.enlarge Set.Subset.rfl (fun e hs ht => (h.outside e (hd _ hs) (hd _ ht)).symm ▸ id),
   fun ht => ht.enlarge Set.Subset.rfl (fun e hs ht => (h.outside e (hd _ hs) (hd _ ht)) ▸ id)⟩

theorem Patch.same (h : Patch s d π U W z G) (hx : π x ≠ z) :
    interval s d π U D x = interval s d π W D x := by
  ext y
  exact h.off (D := D ∩ {v | π v = π x}) (fun _ hv => ne_of_eq_of_ne hv.2 hx)

theorem Patch.rod (h : Patch s d π U W z G) (hx : π x = z)
    (hd : ∀ v, π v = z → v ∈ D) :
    interval s d π W D x = {v | π v = z} := by
  ext y
  refine ⟨fun hy => (interval_info hy).2.1.trans hx,fun hy => ?_⟩
  exact (h.whole x y hx hy).mono fun v hv => ⟨hd v hv,Eq.trans hv hx.symm⟩

theorem Patch.step (h : Patch s d π U W z G) (hx : π x ≠ z) (hy : π y ≠ z) :
    Step s d U x y e ↔ Step s d W x y e := by
  have ho (U : E → Bool) (he : Step s d U x y e) := he.ends (P := fun x => π x ≠ z) hx hy
  constructor
  · intro he
    exact ⟨(h.outside e (ho U he).1 (ho U he).2).trans he.1,he.2⟩
  intro he
  exact ⟨(h.outside e (ho W he).1 (ho W he).2).symm.trans he.1,he.2⟩

theorem Patch.retain (h : Patch s d π U W z G) (hx : π x ≠ z)
    (hy : π y = z) (he : Step s d U x y e) (hg : e ∈ G) : Step s d W x y e := by
  have hu : leads s d π U z e x := ⟨hx,y,hy,he⟩
  exact ⟨(h.kept e hu.good.2).mpr hg,he.2⟩

theorem Patch.enter (h : Patch s d π U W z G) (hx : π x ≠ z)
    (hy : π y = z) (he : Step s d W x y e) : e ∈ G := by
  have hu : leads s d π W z e x := ⟨hx,y,hy,he⟩
  exact (h.kept e hu.good.2).mp he.1

end TFIMCKG.Glue
