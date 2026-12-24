module

public import TFIMCKG.NewResults.Glue.Portion

/-!
# Restrict a physical path to an interval of levels

Appendix J.8.3–4, L5314–5316, L5341–5343. Temporal steps may stay
on the same level. The path can backtrack arbitrarily often before
its last departure from the first face.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Glue
open scoped Classical

variable {V E : Type} {s d : E → V} {U : E → Bool} {x y : V} {C : Set V}
  {l r : ℕ} {X : V → ℕ}

/-- The coordinate increases by at most one in either orientation. -/
def UnitSteps (s d : E → V) (C : Set V) (X : V → ℕ) : Prop :=
  ∀ e, s e ∈ C → d e ∈ C → X (s e) ≤ X (d e) + 1 ∧ X (d e) ≤ X (s e) + 1

theorem UnitSteps.mono {D : Set V} (h : UnitSteps s d C X) (hd : D ⊆ C) :
    UnitSteps s d D X := fun e hs ht => h e (hd hs) (hd ht)

theorem UnitSteps.step (h : UnitSteps s d C X) {e : E}
    (he : Step s d U x y e) (hx : x ∈ C) (hy : y ∈ C) : X y ≤ X x + 1 := by
  rcases he.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (h e hx hy).2
  exact (h e hy hx).1

theorem Via.until (h : Via s d U C x y) (hs : UnitSteps s d C X)
    (hx : X x ≤ r) (hy : r ≤ X y) :
    ∃ b, X b = r ∧ Via s d U (C ∩ {v | X v ≤ r}) x b := by
  rcases hx.eq_or_lt with hx|hx
  · exact ⟨_,hx,.refl ⟨h.left,hx.le⟩⟩
  obtain ⟨e,u,v,hp,he,hv,hn⟩ := h.first (H := {v | X v < r}) hx (not_lt.mpr hy)
  have hu : X u < r := hp.right.2
  have h₀ := hs.step he hp.right.1 hv
  have hv' : X v = r := le_antisymm (h₀.trans hu) (le_of_not_gt hn)
  exact ⟨_,hv',(hp.mono (H := C ∩ {v | X v ≤ r}) (fun _ h => ⟨h.1,Nat.le_of_lt h.2⟩)).trans
    (he.via ⟨hp.right.1,hu.le⟩ ⟨hv,hv'.le⟩)⟩

theorem Via.after (h : Via s d U C x y) (hs : UnitSteps s d C X)
    (hx : X x ≤ l) (hy : l ≤ X y) :
    ∃ a, X a = l ∧ Via s d U (C ∩ {v | l ≤ X v}) a y := by
  rcases hy.eq_or_lt with hy|hy
  · exact ⟨_,hy.symm,.refl ⟨h.right,hy.le⟩⟩
  obtain ⟨e,v,u,hp,he,hu,hn⟩ := h.symm.first (H := {v | l < X v}) hy (not_lt.mpr hx)
  have hv : l < X v := hp.right.2
  have h₀ := hs.step he.symm hu hp.right.1
  have hu' : X u = l := le_antisymm (le_of_not_gt hn) (Nat.le_of_succ_le_succ (hv.trans_le h₀))
  exact ⟨_,hu',(he.symm.via (D := C ∩ {v | l ≤ X v}) ⟨hu,hu'.ge⟩ ⟨hp.right.1,hv.le⟩).trans
    (hp.symm.mono (fun _ h => ⟨h.1,Nat.le_of_lt h.2⟩))⟩

theorem Via.clip (h : Via s d U C x y) (hs : UnitSteps s d C X)
    (hx : X x ≤ l) (hl : l ≤ r) (hy : r ≤ X y) :
    ∃ a b, X a = l ∧ X b = r ∧ Via s d U (C ∩ {v | l ≤ X v ∧ X v ≤ r}) a b := by
  obtain ⟨b,hb,hp⟩ := h.until hs (hx.trans hl) hy
  obtain ⟨a,ha,ha'⟩ := hp.after (hs.mono Set.inter_subset_left) hx (hl.trans hb.ge)
  exact ⟨_,_,ha,hb,ha'.mono fun _ h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem Via.footprint (h : Via s d U C x y) :
    ∃ Q ⊆ C, x ∈ Q ∧ y ∈ Q ∧ ∀ v ∈ Q, Via s d U Q x v := by
  let Q := {v | Via s d U C x v}
  refine ⟨Q,fun _ hv => Via.right hv,.refl h.left,h,?_⟩
  intro v hv
  change Via _ _ _ _ _ _ at hv
  refine ⟨Via.refl h.left,hv,fkIntrinsicConnected_retain hv.path ?_⟩
  intro e he hu
  obtain ⟨ht,hc⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨hs,hd⟩ := of_decide_eq_true hc
  exact Bool.and_eq_true_iff.mpr ⟨ht,decide_eq_true ⟨⟨h.left,hs,hu⟩,
    ⟨h.left,hd,.trans _ _ _ hu (.rel _ _ ⟨e,he,rfl,rfl⟩)⟩⟩⟩

end TFIMCKG.Glue
