module

public import TFIMCKG.NewResults.Glue.Choice

/-!
# A canonical physical crossing

Appendix J.7.2, pp. 131–132, L5236–5240. Choose an exit only if
it admits a suffix after deleting the current interval. The footprint
contains each entire interval used, and carries a physical crossing
on its own. No choice of a representative bridge is needed to
determine this footprint.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Glue
open scoped Classical

variable {E V R : Type} (s d : E → V) (π : V → R) (rank : V → ℕ)
  (U : E → Bool) (φ : R → Bool) (Y : Set V)

/-- The canonical footprint starting from x with remaining domain D. -/
inductive Route : Set V → V → Set V → Prop
  | stop {D x} (hx : x ∈ D) (hy : x ∈ Y) :
    Route D x (interval s d π U D x)
  | more {D x y C} (hx : x ∉ Y)
      (hy : First rank (φ (π x)) (next s d π U D x Y) y)
      (tail : Route (D \ interval s d π U D x) y C) :
    Route D x (interval s d π U D x ∪ C)

def Crossing (X C : Set V) : Prop :=
  ∃ x, First rank false (fun x => x ∈ X ∧ To s d U Set.univ x Y) x ∧
    Route s d π rank U φ Y Set.univ x C

variable {s d π rank U φ Y} {x y : V} {X D C C' : Set V}

theorem To.mem (h : To s d U D x Y) : x ∈ D := by
  obtain ⟨_,_,hv⟩ := h
  exact hv.left

theorem Route.exists [Fintype V] (rank : V → ℕ) (φ : R → Bool) {D : Set V} {x : V}
    (hY : Rods π Y) (ht : To s d U D x Y) :
    ∃ C, Route s d π rank U φ Y D x C := by
  induction hn : D.ncard using Nat.strong_induction_on generalizing D x with
  | h n ih =>
    by_cases hx : x ∈ Y
    · exact ⟨_,.stop ht.mem hx⟩
    obtain ⟨y,hy⟩ := First.exists rank (φ (π x)) (ht.next hY hx)
    have hl : (D \ interval s d π U D x).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard ⟨Set.sdiff_subset,fun h => (h ht.mem).2 (mem_interval ht.mem)⟩
    obtain ⟨C,hC⟩ := ih _ hl hy.1.2 rfl
    exact ⟨_,.more hx hy hC⟩

theorem Route.unique (hr : Function.Injective rank)
    (h : Route s d π rank U φ Y D x C) (h' : Route s d π rank U φ Y D x C') : C = C' := by
  induction h generalizing C' with
  | stop _ hy =>
    cases h' with
    | stop => rfl
    | more hx => exact (hx hy).elim
  | more hx hy _ ih =>
    cases h' with
    | stop _ ht => exact (hx ht).elim
    | more _ hy' ht =>
      cases hy.unique hy' hr
      rw [ih ht]

theorem Route.inside (h : Route s d π rank U φ Y D x C) : C ⊆ D := by
  induction h with
  | stop => exact fun _ ha => (interval_info ha).1
  | more _ _ _ ih =>
    exact Set.union_subset (fun _ ha => (interval_info ha).1) (ih.trans Set.sdiff_subset)

theorem interval_via {y : V} (h : y ∈ interval s d π U D x) :
    Via s d U (interval s d π U D x) x y := by
  change Via _ _ _ _ _ _ at h
  have hc : fkIntrinsicConnected s d (orderedAnnulusRegionMask s d (interval s d π U D x) U)
      x y := by
    refine fkIntrinsicConnected_retain h.path ?_
    intro e he ht
    have ha : s e ∈ interval s d π U D x :=
      ⟨h.left,(of_decide_eq_true (Bool.and_eq_true_iff.mp he).2).1,ht⟩
    have hb : d e ∈ interval s d π U D x :=
      ⟨h.left,(of_decide_eq_true (Bool.and_eq_true_iff.mp he).2).2,
        .trans _ _ _ ht (.rel _ _ ⟨e,he,rfl,rfl⟩)⟩
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp he).1,decide_eq_true ⟨ha,hb⟩⟩
  exact ⟨mem_interval h.left.1,h,hc⟩

theorem Route.path (h : Route s d π rank U φ Y D x C) : To s d U C x Y := by
  induction h with
  | stop hx hy => exact ⟨_,hy,Via.refl (mem_interval hx)⟩
  | more hx hy _ ih =>
    obtain ⟨e,u,hu,he⟩ := hy.1.1
    exact (ih.mono Set.subset_union_right).pre
      (((interval_via hu).mono Set.subset_union_left).trans (he.via (.inl hu) (.inr ih.mem)))

theorem Route.visits (h : Route s d π rank U φ Y D x C) {v : V} (hv : v ∈ C) :
    Via s d U C x v := by
  induction h with
  | stop => exact interval_via hv
  | more _ hy ht ih =>
    rcases hv with h|h
    · exact (interval_via h).mono Set.subset_union_left
    obtain ⟨e,u,hu,he⟩ := hy.1.1
    exact (((interval_via hu).mono Set.subset_union_left).trans
      (he.via (.inl hu) (.inr ht.path.mem))).trans ((ih h).mono Set.subset_union_right)

theorem Crossing.exists [Fintype V] (rank : V → ℕ) (φ : R → Bool)
    (hY : Rods π Y) (h : PortConnection s d X Y U) :
    ∃ C, Crossing s d π rank U φ Y X C := by
  obtain ⟨u,hu,v,hv,hc⟩ := h
  obtain ⟨x,hx⟩ := First.exists rank false (P := fun x => x ∈ X ∧ To s d U Set.univ x Y)
    ⟨u,hu,v,hv,Via.univ_iff.mpr hc⟩
  obtain ⟨C,hC⟩ := Route.exists rank φ hY hx.1.2
  exact ⟨C,x,hx,hC⟩

theorem Crossing.unique (hr : Function.Injective rank)
    (h : Crossing s d π rank U φ Y X C) (h' : Crossing s d π rank U φ Y X C') :
    C = C' := by
  obtain ⟨x,hx,hc⟩ := h
  obtain ⟨y,hy,hd⟩ := h'
  cases hx.unique hy hr
  exact hc.unique hr hd

end TFIMCKG.Glue
