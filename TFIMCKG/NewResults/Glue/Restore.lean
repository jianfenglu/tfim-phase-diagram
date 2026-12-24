module

public import TFIMCKG.NewResults.Glue.Patch

/-!
# No earlier exit can preempt the canonical prefix

Appendix J.7.3, L5250. The old graph can be used up to a first
entrance to the modified rod. A non-branch entrance can then be
followed by an available old continuation, without reintroducing
any of the earlier intervals.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Glue
open scoped Classical

variable {E V R : Type} (s d : E → V) (π : V → R) (U W : E → Bool)
  (z : R) (a : V) (D Y : Set V)

/-- All exterior endpoints except a have a suffix available in D. -/
def Returns : Prop :=
  ∀ e x, leads s d π W z e x → x ≠ a → To s d U D x Y

variable {s d π U W z a D Y} {G : Set E} {x y v u : V} {H : Set V}

theorem Returns.mono (h : Returns s d π U W z a D Y) (hd : D ⊆ H) :
    Returns s d π U W z a H Y :=
  fun e x he hx => (h e x he hx).mono hd

theorem Patch.restore (h : Patch s d π U W z G)
    (hr : ∀ e u, u ∈ D → leads s d π W z e u → u ≠ a → To s d U D u Y)
    (hx : π x ≠ z) (ha : ¬ fkIntrinsicConnected s d U x a) (ht : To s d W D x Y) :
    To s d U D x Y := by
  obtain ⟨y,hy,hc⟩ := ht
  by_cases he : ∃ u, π u = z ∧ Via s d W D x u
  · obtain ⟨u,hu,hxu⟩ := he
    obtain ⟨e,w,v,hp,he,_,hv⟩ :=
      hxu.first (H := {v | π v ≠ z}) hx (not_not.mpr hu)
    have hp' := (h.off (D := D ∩ {v | π v ≠ z}) (fun _ h => h.2)).mpr hp
    have hw : w ≠ a := by
      rintro rfl
      exact ha hp'.connected
    exact (hr e w hp.right.1 ⟨hp.right.2,v,not_not.mp hv,he⟩ hw).pre (hp'.mono Set.inter_subset_left)
  refine ⟨y,hy,hc.left,hc.right,fkIntrinsicConnected_retain hc.path ?_⟩
  intro e he' hu
  obtain ⟨hw,hD⟩ := Bool.and_eq_true_iff.mp he'
  have hs : π (s e) ≠ z := fun hs => he ⟨s e,hs,hc.left,(of_decide_eq_true hD).1,hu⟩
  have hd : π (d e) ≠ z := fun hd => he ⟨d e,hd,hc.left,(of_decide_eq_true hD).2,
    .trans _ _ _ hu (.rel _ _ ⟨e,he',rfl,rfl⟩)⟩
  exact Bool.and_eq_true_iff.mpr ⟨(h.outside _ hs hd).symm.trans hw,hD⟩

theorem next.connected (h : next s d π U D x Y y) :
    fkIntrinsicConnected s d U x y := by
  obtain ⟨⟨e,u,hu,he⟩,_⟩ := h
  exact .trans _ _ _ (interval_info hu).2.2.connected he.connected

/-- A new entrance along the selected step, or a surviving old continuation. -/
def Incoming (s d : E → V) (π : V → R) (U W : E → Bool) (z : R) (a : V)
    (D I Y : Set V) (y : V) : Prop :=
  ∀ e p q, π p ≠ z → π q = z → Step s d W p q e → p ≠ a →
    (p ∈ I ∧ q = y) ∨ To s d U (D \ I) p Y

theorem Patch.earlier (h : Patch s d π U W z G)
    (hx : π x ≠ z) (ha : ¬ fkIntrinsicConnected s d U x a)
    (htop : next s d π U D x Y v)
    (hr : Incoming s d π U W z a D (interval s d π U D x) Y v)
    (hy : next s d π W D x Y y) : next s d π U D x Y y := by
  unfold next at hy
  rw [← h.same hx] at hy
  obtain ⟨⟨e,u,hu,he⟩,ht⟩ := hy
  have hu₀ := interval_info hu
  have hu' := ne_of_eq_of_ne hu₀.2.1 hx
  have hne : u ≠ a := by
    rintro rfl
    exact ha hu₀.2.2.connected
  by_cases hy' : π y = z
  · rcases hr e u y hu' hy' he hne with ⟨_,rfl⟩|ht'
    · exact htop
    exact (ht'.mem.2 hu).elim
  have he' := (h.step hu' hy').mpr he
  refine ⟨⟨e,u,hu,he'⟩,h.restore (a := a) ?_ hy' ?_ ht⟩
  · rintro e p hp ⟨hp',q,hq,he⟩ hn
    exact (hr e p q hp' hq he hn).resolve_left fun hi => hp.2 hi.1
  exact fun ht => ha (.trans _ _ _ hu₀.2.2.connected (.trans _ _ _ he'.connected ht))

theorem Patch.outside_to (h : Patch s d π U W z G) (hd : ∀ v ∈ D, π v ≠ z)
    (ht : To s d U D x Y) : To s d W D x Y := by
  obtain ⟨y,hy,hc⟩ := ht
  exact ⟨y,hy,(h.off hd).mp hc⟩

end TFIMCKG.Glue
