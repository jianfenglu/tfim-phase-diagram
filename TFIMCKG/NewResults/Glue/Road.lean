module

public import TFIMCKG.OrderedAnnulusActiveLabels
public import TFIMCKG.NewResults.Target.Reach

/-!
# Paths with forbidden vertices

Appendix J.7.1–3, pp. 131–133, L5219–5250. Keep the original bond
labels, including parallel bridges at different times. Both endpoint
conditions matter when a path has length zero. A first exit leaves a
prefix entirely within the smaller region.
-/

@[expose] public noncomputable section
namespace TFIMCKG
namespace Glue
open scoped Classical

variable {E V : Type} (s d : E → V) (U : E → Bool) (D : Set V) (x y : V)

/-- An unoriented step on a specific occupied label. -/
def Step (e : E) : Prop :=
  U e = true ∧ ((s e = x ∧ d e = y) ∨ (d e = x ∧ s e = y))

/-- Open connectivity inside the vertex set D. -/
structure Via : Prop where
  left : x ∈ D
  right : y ∈ D
  path : fkIntrinsicConnected s d (orderedAnnulusRegionMask s d D U) x y

def To (Y : Set V) := ∃ y ∈ Y, Via s d U D x y

variable {s d U D x y} {W : E → Bool} {H L Y : Set V} {u v : V} {e : E}

theorem Step.symm (h : Step s d U x y e) : Step s d U y x e :=
  ⟨h.1,h.2.elim (fun t => Or.inr t.symm) (fun t => Or.inl t.symm)⟩

theorem Step.ends (h : Step s d U x y e) {P : V → Prop} (hx : P x) (hy : P y) :
    P (s e) ∧ P (d e) := by
  rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨hx,hy⟩
  exact ⟨hy,hx⟩

theorem Step.connected (h : Step s d U x y e) : fkIntrinsicConnected s d U x y :=
  h.2.elim (fun t => .rel _ _ ⟨e,h.1,t⟩) fun t => .symm _ _ (.rel _ _ ⟨e,h.1,t.symm⟩)

theorem Step.via (h : Step s d U x y e) (hx : x ∈ D) (hy : y ∈ D) : Via s d U D x y := by
  have hm : Step s d (orderedAnnulusRegionMask s d D U) x y e :=
    ⟨Bool.and_eq_true_iff.mpr ⟨h.1,decide_eq_true (h.ends (P := D) hx hy)⟩,h.2⟩
  exact ⟨hx,hy,hm.connected⟩

theorem Via.refl (hx : x ∈ D) : Via s d U D x x := ⟨hx,hx,.refl _⟩

theorem Via.connected (h : Via s d U D x y) : fkIntrinsicConnected s d U x y :=
  fkIntrinsicConnected_mono (orderedAnnulusRegionMask_le s d D U) h.path

theorem Via.symm (h : Via s d U D x y) : Via s d U D y x :=
  ⟨h.right,h.left,.symm _ _ h.path⟩

theorem Via.trans (h : Via s d U D x y) (g : Via s d U D y u) : Via s d U D x u :=
  ⟨h.left,g.right,.trans _ _ _ h.path g.path⟩

theorem Via.enlarge (h : Via s d U D x y) (hd : D ⊆ H)
    (he : ∀ e, s e ∈ D → d e ∈ D → U e = true → W e = true) :
    Via s d W H x y := by
  refine ⟨hd h.left,hd h.right,fkIntrinsicConnected_mono ?_ h.path⟩
  intro e
  refine Bool.le_iff_imp.mpr fun h => Bool.and_eq_true_iff.mpr ?_
  obtain ⟨hu,hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hs,ht⟩ := of_decide_eq_true hc
  exact ⟨he e hs ht hu,decide_eq_true ⟨hd hs,hd ht⟩⟩

theorem Via.mono (h : Via s d U D x y) (hd : D ⊆ H) : Via s d U H x y :=
  h.enlarge hd fun _ _ _ => id

theorem Via.univ_iff : Via s d U Set.univ x y ↔ fkIntrinsicConnected s d U x y := by
  refine ⟨Via.connected,fun h => ⟨Set.mem_univ _,Set.mem_univ _,?_⟩⟩
  refine fkIntrinsicConnected_mono ?_ h
  intro e
  exact Bool.le_iff_imp.mpr fun he => Bool.and_eq_true_iff.mpr
    ⟨he,decide_eq_true ⟨Set.mem_univ (s e),Set.mem_univ (d e)⟩⟩

theorem Via.first (h : Via s d U D x y) (hx : x ∈ H) (hy : y ∉ H) :
    ∃ e u v, Via s d U (D ∩ H) x u ∧ Step s d U u v e ∧ v ∈ D ∧ v ∉ H := by
  obtain ⟨e,u,v,he,hu,hv,ht,hc⟩ := orderedFKIntrinsic_first_crossing s d H _ hx hy h.path
  obtain ⟨he,hs⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨hs,hd⟩ := of_decide_eq_true hs
  have huv : u ∈ D ∧ v ∈ D := by
    rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hs,hd⟩
    exact ⟨hd,hs⟩
  refine ⟨e,u,v,⟨⟨h.left,hx⟩,⟨huv.1,hu⟩,?_⟩,⟨he,ht⟩,huv.2,hv⟩
  refine fkIntrinsicConnected_mono ?_ hc
  intro i
  refine Bool.le_iff_imp.mpr fun hi => Bool.and_eq_true_iff.mpr ?_
  obtain ⟨hi,ha⟩ := Bool.and_eq_true_iff.mp hi
  obtain ⟨hi,hb⟩ := Bool.and_eq_true_iff.mp hi
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true ha
  obtain ⟨h₃,h₄⟩ := of_decide_eq_true hb
  exact ⟨hi,decide_eq_true ⟨⟨h₃,h₁⟩,⟨h₄,h₂⟩⟩⟩

theorem Via.last (h : Via s d U D x y) (hx : x ∈ H) (hy : y ∉ H) :
    ∃ e u v, u ∈ D ∩ H ∧ Step s d U u v e ∧ Via s d U (D \ H) v y := by
  obtain ⟨e,v,u,hv,he,hu,hu'⟩ := h.symm.first (H := Hᶜ) hy (not_not.mpr hx)
  exact ⟨e,u,v,⟨hu,not_not.mp hu'⟩,he.symm,hv.symm⟩

theorem To.mono (h : To s d U D x Y) (hd : D ⊆ H) : To s d U H x Y := by
  obtain ⟨v,hv,hu⟩ := h
  exact ⟨v,hv,hu.mono hd⟩

theorem To.pre (h : To s d U D y Y) (hx : Via s d U D x y) : To s d U D x Y := by
  obtain ⟨v,hv,hu⟩ := h
  exact ⟨v,hv,hx.trans hu⟩
end Glue

end TFIMCKG
