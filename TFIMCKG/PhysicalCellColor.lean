module
public import TFIMCKG.SpinCellPartition

/-! # Uniformly bounded coloring of the actual padded physical cells

A greedy finite coloring only needs the overlap bound; no divisibility or
periodic seam alignment is assumed. This gives a genuine bounded-depth layer
decomposition on both the torus and the free square.
-/
@[expose] public noncomputable section
namespace TFIMCKG

private theorem finite_overlap_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A] (sym : ∀ u v, A u v → A v u) (d : ℕ)
    (hd : ∀ u, (Finset.univ.filter (A u)).card ≤ d) :
    ∃ c : V → Fin (d+1), ∀ u v, u ≠ v → A u v → c u ≠ c v := by
  classical
  have aux (s : Finset V) : ∃ c : V → Fin (d+1),
      ∀ u ∈ s, ∀ v ∈ s, u ≠ v → A u v → c u ≠ c v := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert x s hx ih =>
      obtain ⟨c,hc⟩ := ih
      let forbidden := (s.filter (A x)).image c
      have hcard : forbidden.card ≤ d := Finset.card_image_le.trans
        ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))).trans (hd x))
      obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s:=forbidden) (t:=(Finset.univ : Finset (Fin (d+1)))) (by simpa using Nat.lt_succ_of_le hcard)
      have hnew (v : V) (hv : v∈s) (hr : A x v) : a ≠ c v := fun h =>
        ha (h ▸ Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv,hr⟩,rfl⟩)
      refine ⟨Function.update c x a,?_⟩
      intro u hu v hv huv huv'
      rcases Finset.mem_insert.mp hu with rfl|hus
      · have hvm : v ∈ s := (Finset.mem_insert.mp hv).resolve_left (Ne.symm huv)
        simpa [Function.update_self,Function.update_of_ne (Ne.symm huv)] using hnew v hvm huv'
      · rcases Finset.mem_insert.mp hv with rfl|hv
        · simpa [Function.update_self,Function.update_of_ne huv] using (hnew u hus (sym u v huv')).symm
        · have hu' : u ≠ x := fun h => hx (h ▸ hus)
          have hv' : v ≠ x := fun h => hx (h ▸ hv)
          simpa [Function.update_of_ne hu',Function.update_of_ne hv'] using hc u hus v hv huv huv'
  obtain ⟨c,hc⟩ := aux Finset.univ
  exact ⟨c,fun u v => hc u (Finset.mem_univ _) v (Finset.mem_univ _)⟩

/-- A physical coloring with volume-independent depth (the crude bound 842).
Two distinct cells of the same color have disjoint padded supports, not just
disjoint cores. -/
theorem spinCellPadded_coloring {L r : ℕ} (b : Boundary) (hr : 0<r) (hrL : r≤L) :
    ∃ c : SpinCellLabel L r → Fin (29^2+1), ∀ u v, u ≠ v → c u = c v →
      Disjoint (spinCellPadded b hr hrL u) (spinCellPadded b hr hrL v) := by
  classical
  obtain ⟨c,hc⟩ := finite_overlap_coloring (fun u v => ¬Disjoint (spinCellPadded b hr hrL u)
    (spinCellPadded b hr hrL v)) (fun _ _ h h' => h h'.symm) _ (spinCellPadded_overlap_card b hr hrL)
  exact ⟨c,fun u v h h' => by_contra fun hn => hc u v h hn h'⟩

end TFIMCKG
