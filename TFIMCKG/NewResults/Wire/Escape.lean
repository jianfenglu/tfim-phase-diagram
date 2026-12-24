module

public import TFIMCKG.NewResults.Glue.Road

/-!
# Components reaching out of a finite window

Appendix J.9.3, p. 140, L5387–5396. Distinguish components only
inside H. The test for escaping H reads the crossing edges and is
independent of all further labels. Replacing a box can change only
edges with both endpoints in the box.
-/

@[expose] public section
namespace TFIMCKG.Wire
open Glue

variable {V E : Type} (s d : E → V) (U W : E → Bool) (D H : Set V)

/-- Changes confined to internal labels. -/
def Agree : Prop := ∀ e, s e ∉ D ∨ d e ∉ D → U e = W e

/-- Connectivity within the box, retaining all time coordinates. -/
def Solid : Prop := ∀ x ∈ D, ∀ y ∈ D, Via s d U D x y

def Escapes (H : Set V) (x : V) : Prop := ∃ y ∉ H, fkIntrinsicConnected s d U x y

/-- At least k different components meeting D reach out of H. -/
def Several (k : ℕ) : Prop :=
  ∃ a : Fin k → V, (∀ i, a i ∈ D ∧ Escapes s d U H (a i)) ∧
    Pairwise fun i j => ¬ Via s d U H (a i) (a j)

variable {s d U W D H} {L X : Set V} {x y : V} {e : E} {k : ℕ}

theorem Agree.symm (h : Agree s d U W D) : Agree s d W U D :=
  fun e he => (h e he).symm

theorem Agree.step (h : Agree s d U W D) (he : Step s d U x y e) (hy : y ∉ D) :
    Step s d W x y e := by
  refine ⟨?_,he.2⟩
  rw [← h e (by rcases he.2 with ⟨_,h'⟩|⟨_,h'⟩
                · exact Or.inr (h'.symm ▸ hy)
                · exact Or.inl (h'.symm ▸ hy))]
  exact he.1

theorem Agree.via (h : Agree s d U W D) (hv : Via s d U (H \ D) x y) :
    Via s d W (H \ D) x y :=
  hv.enlarge Set.Subset.rfl (fun e hs _ he => (h e (Or.inl hs.2)).symm.trans he)

theorem Agree.off (h : Agree s d U W D) (hd : Disjoint H D) (hv : Via s d U H x y) :
    Via s d W H x y :=
  hv.enlarge Set.Subset.rfl fun e hs _ he =>
    (h e (Or.inl (Set.disjoint_left.mp hd hs))).symm.trans he

theorem Escapes.first (h : Escapes s d U H x) (hx : x ∈ H) :
    ∃ e u v, Via s d U H x u ∧ Step s d U u v e ∧ v ∉ H := by
  obtain ⟨y,hy,hc⟩ := h
  obtain ⟨e,u,v,hu,he,_,hv⟩ := (Via.univ_iff.mpr hc).first hx hy
  exact ⟨e,u,v,hu.mono Set.inter_subset_right,he,hv⟩

theorem Escapes.pre (h : Escapes s d U H y) (hx : fkIntrinsicConnected s d U x y) :
    Escapes s d U H x := by
  obtain ⟨z,hz,hc⟩ := h
  exact ⟨z,hz,.trans _ _ _ hx hc⟩

theorem Escapes.mono (h : Escapes s d U H x) (hL : L ⊆ H) : Escapes s d U L x := by
  obtain ⟨z,hz,hc⟩ := h
  exact ⟨z,fun ht => hz (hL ht),hc⟩

theorem Escapes.off (h : Escapes s d U H x) (hx : x ∈ H) (ha : Agree s d U W D)
    (hd : Disjoint H D) : Escapes s d W H x := by
  obtain ⟨e,u,v,hu,he,hv⟩ := h.first hx
  exact ⟨v,hv,.trans _ _ _ (ha.off hd hu).connected
    (ha.step he.symm (Set.disjoint_left.mp hd hu.right)).symm.connected⟩

theorem Several.mono (h : Several s d U D H k) (hX : D ⊆ X) (hL : L ⊆ H) :
    Several s d U X L k := by
  obtain ⟨a,ha,hp⟩ := h
  exact ⟨a,fun i => ⟨hX (ha i).1,(ha i).2.mono hL⟩,fun _ _ hij hc => hp hij (hc.mono hL)⟩

theorem Several.off (h : Several s d U L H k) (hl : L ⊆ H) (ha' : Agree s d U W D)
    (hd : Disjoint H D) : Several s d W L H k := by
  obtain ⟨a,ha,hp⟩ := h
  exact ⟨a,fun i => ⟨(ha i).1,(ha i).2.off (hl (ha i).1) ha' hd⟩,
    fun _ _ hij hc => hp hij (ha'.symm.off hd hc)⟩

end TFIMCKG.Wire
