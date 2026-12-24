module

public import TFIMCKG.NewResults.Glue.Recover

/-!
# An uninterrupted portion from the first entry

Appendix J.7.1–2, L5219–5240. Replace a constrained path by the
footprint Q of its designated portion. It suffices to avoid the
forbidden rods on Q, even if the lead-in meets them. The first
entrance to the chosen rod may lie on the boundary of the mask.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Glue
open scoped Classical

variable {E V R : Type} (s d : E → V) (π : V → R)
  (U U' : E → Bool) (A X Y H Q C : Set V) (x : V)

/-- The occupied edges of the smaller graph are supported on H. -/
def Internal : Prop := ∀ e, U e = true → s e ∈ H ∧ d e ∈ H

/-- A connected part of the path, starting at its first vertex in H. -/
structure Portion : Prop where
  inside : Q ⊆ H
  entry : x ∈ Q
  prefixPath : ∃ p ∈ A, Via s d U' (Hᶜ ∪ {x}) p x
  part : ∀ q ∈ Q, Via s d U Q x q

/-- Projected contact with every crossing footprint, in either direction. -/
def Transverse : Prop :=
  ∀ C, (∃ v ∈ X, To s d U C v Y) → ∃ q ∈ Q, ∃ w ∈ C, π q = π w

/-- The path hitting hypothesis in the only form needed below. -/
def Budget (m : ℕ) : Prop :=
  ∀ F : Finset R, F.card < m → ∃ Q x,
    Portion s d U U' A H Q x ∧ Transverse s d π U X Y Q ∧ ∀ q ∈ Q, π q ∉ F

variable {s d π U U' A X Y H Q C x} {rank : V → ℕ} {φ : R → Bool}
  {z : R} {q w : V}

theorem Transverse.flip (h : Transverse s d π U X Y Q) : Transverse s d π U Y X Q := by
  rintro C ⟨v,hv,u,hu,hc⟩
  exact h C ⟨u,hu,v,hv,hc.symm⟩

theorem Internal.mem (h : Internal s d U H) (hx : X ⊆ H)
    (hr : reachesPort s d X U x) : x ∈ H := by
  obtain ⟨u,hu,hc⟩ := hr
  have hk : fkColorCompatible s d U (fun t => decide (t ∈ H)) := by
    intro e he
    simp only [(h e he).1,(h e he).2,decide_true]
  exact of_decide_eq_true ((fkIntrinsicConnected_color_eq hk hc).trans (decide_eq_true (hx hu)))

theorem Portion.missing (h : Portion s d U U' A H Q x) (hle : U ≤ U')
    (hf : ¬ Joined s d U U' A X Y) :
    ¬ reachesPort s d X U x ∨ ¬ reachesPort s d Y U x := by
  by_cases hx : reachesPort s d X U x
  · refine Or.inr fun hy => hf ?_
    obtain ⟨u,hu,hxu⟩ := hx
    obtain ⟨v,hv,hxv⟩ := hy
    obtain ⟨p,hp,hpx⟩ := h.prefixPath
    exact ⟨u,hu,⟨v,hv,Via.univ_iff.mpr (.trans _ _ _ (.symm _ _ hxu) hxv)⟩,
      p,hp,.trans _ _ _ (.symm _ _ (fkIntrinsicConnected_mono hle hxu)) hpx.symm.connected⟩
  exact .inl hx

theorem Crossing.avoids (hc : Crossing s d π rank U φ Y X C)
    (hle : U ≤ U') (hf : ¬ Joined s d U U' A X Y) (hw : w ∈ C) : w ∉ A := by
  obtain ⟨v,hv,hc⟩ := hc
  exact fun h => hf ⟨v,hv.1.1,hv.1.2,w,h,fkIntrinsicConnected_mono hle (hc.visits hw).connected⟩

theorem Portion.arrival (h : Portion s d U U' A H Q x)
    (hle : U ≤ U') (hint : Internal s d U H) (hx : X ⊆ H)
    (ha : Rods π A) (hr : Rods π X)
    (hf : ¬ Joined s d U U' A X Y) (hm : ¬ reachesPort s d X U x)
    (hc : Crossing s d π rank U φ Y X C)
    (hq : q ∈ Q) (hw : w ∈ C) (he : π q = π w) :
    ∃ j a, Arrival s d π U U' A X C (π q) j a := by
  obtain ⟨p,hp,hpx⟩ := h.prefixPath
  have hp' : π p ≠ π q := fun ht => hc.avoids hle hf hw (ha hp (ht.trans he).symm)
  have hpro : Via s d U' (Hᶜ ∪ Q) p q :=
    (hpx.mono (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr h.entry))).trans
      ((h.part q hq).enlarge Set.subset_union_right (fun e _ _ => Bool.le_iff_imp.mp (hle e)))
  obtain ⟨j,a,b,hpa,hj,_,hb⟩ := hpro.first (H := {v | π v ≠ π q}) hp' (not_not.mpr rfl)
  refine ⟨j,a,⟨w,hw,he.symm⟩,?_,?_,⟨p,hp,hpa.mono Set.inter_subset_right⟩,
    hpa.right.2,b,not_not.mp hb,hj⟩
  · exact fun v hv hv' => hm ⟨q,hr hv hv'.symm,(h.part q hq).connected⟩
  intro hu
  rcases hpa.right.1 with h₀|h₀
  · exact h₀ (hint.mem hx hu)
  exact hm (hu.pre (h.part a h₀).connected)

end TFIMCKG.Glue
