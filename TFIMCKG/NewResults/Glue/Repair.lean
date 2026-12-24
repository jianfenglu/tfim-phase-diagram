module

public import TFIMCKG.NewResults.Glue.Land

/-!
# Keeping the prefix of the canonical route

Appendix J.7.3, L5248–5250. Work backwards from the first interval
over z. At each earlier interval the chosen exit is still available,
and a newly possible exit would already have worked on the input.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Glue
open scoped Classical

variable {E V R : Type} {s d : E → V} {π : V → R} {rank : V → ℕ}
  {U W : E → Bool} {φ : R → Bool} {D Y C : Set V} {x y a : V} {z : R}
  {L G : Set E} {b : Bool} [DecidableEq R]

private theorem Patch.advance (h : Patch s d π U W z G)
    (hx : x ∉ Y) (hz : π x ≠ z) (ha : ¬ fkIntrinsicConnected s d U x a)
    (hy : First rank (φ (π x)) (next s d π U D x Y) y)
    (hs : ∃ e u, u ∈ interval s d π U D x ∧ Step s d W u y e)
    (hr : Incoming s d π U W z a D (interval s d π U D x) Y y)
    (ht : Repaired s d π rank U W (Function.update φ z b) Y (D \ interval s d π U D x) y z) :
    Returns s d π U W z a D Y ∧ Repaired s d π rank U W (Function.update φ z b) Y D x z := by
  constructor
  · rintro e p ⟨hp,q,hq,he⟩ hn
    rcases hr e p q hp hq he hn with ⟨hi,_⟩ | ht
    · exact hy.1.reach.pre (interval_info hi).2.2.symm
    exact ht.mono Set.sdiff_subset
  obtain ⟨C',hC,hz',hc⟩ := ht
  have heq := h.same (D := D) hz
  have hw : First rank (Function.update φ z b (π x)) (next s d π W D x Y) y := by
    rw [Function.update_of_ne hz]
    refine hy.restrict ?_ (fun _ => h.earlier hz ha hy.1 hr)
    unfold next
    rw [← heq]
    exact ⟨hs,hC.path.mono hC.inside⟩
  rw [heq] at hC
  refine ⟨_,.more hx hw hC,fun v hv => Or.inr (hz' v hv),?_⟩
  rintro v (hv|hv) hn
  · rw [← heq] at hv
    exact (interval_info hv).2.2.connected
  exact .trans _ _ _ hy.1.connected (hc v hv hn)

theorem Route.repair [Fintype V] (hc : Route s d π rank U φ Y D x C)
    (hY : Rods π Y) (hL : ∀ j ∈ L, leads s d π U z j a)
    (hz : π x ≠ z) (hd : ∀ v, π v = z → v ∈ D)
    (ha : ¬ fkIntrinsicConnected s d U x a) (ht : ∃ v ∈ C, π v = z) :
    ∃ (G : Set E) (b : Bool), Good s d π U z G ∧ L ⊆ G ∧
      ∀ W, Patch s d π U W z G →
        Returns s d π U W z a D Y ∧
        Repaired s d π rank U W (Function.update φ z b) Y D x z := by
  induction hc with
  | stop =>
    obtain ⟨v,hv,hv'⟩ := ht
    exact (hz (((interval_info hv).2.1).symm.trans hv')).elim
  | @more D x y C hx hy _ ih =>
    have hd' : ∀ v, π v = z → v ∈ D \ interval s d π U D x :=
      fun v h => ⟨hd v h,fun hi => hz ((interval_info hi).2.1.symm.trans h)⟩
    obtain ⟨e,u,hu,he⟩ := hy.1.1
    have hu' := ne_of_eq_of_ne (interval_info hu).2.1 hz
    by_cases hzy : π y = z
    · obtain ⟨G,b,hG,hl,hr⟩ := land rank φ hY hd' hL hu hu' hzy he hy.1.2
      refine ⟨G,b,hG,(Set.subset_insert ..).trans hl,fun W h => ?_⟩
      exact h.advance hx hz ha hy ⟨e,u,hu,h.retain hu' hzy he (hl (Set.mem_insert ..))⟩
        (hr W h).1 (hr W h).2
    obtain ⟨v,hv,hv'⟩ := ht
    obtain ⟨G,b,hG,hl,hr⟩ := ih hzy hd'
      (fun h => ha (.trans _ _ _ hy.1.connected h)) ⟨v,hv.resolve_left (hd' v hv').2,hv'⟩
    refine ⟨G,b,hG,hl,fun W h => ?_⟩
    apply h.advance hx hz ha hy ⟨e,u,hu,(h.step hu' hzy).mp he⟩ _ (hr W h).2
    intro j p q hp hq hk hn
    exact Or.inr ((hr W h).1 j p ⟨hp,q,hq,hk⟩ hn)

end TFIMCKG.Glue
