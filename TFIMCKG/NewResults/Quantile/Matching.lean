module

public import TFIMCKG.NewResults.Quantile.Anchor
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Vertex-disjoint pairs from many high-degree anchors

Appendix J.2.5, p. 122, L4938. The endpoints of a maximal matching
cover every edge. Either they include all high-degree vertices or they
include the whole neighborhood of some high-degree vertex.
-/

public section
namespace TFIMCKG
open scoped Classical
open Finset

variable {V : Type*} [Fintype V]

private theorem exists_matching_cover (H : V → V → Prop) :
    ∃ M : Finset (V × V), (∀ e ∈ M, H e.1 e.2) ∧
      (M : Set (V × V)).PairwiseDisjoint (fun e => ({e.1, e.2} : Finset V)) ∧
      ∀ x y, H x y → x ∉ M.biUnion (fun e => ({e.1, e.2} : Finset V)) →
        y ∈ M.biUnion (fun e => ({e.1, e.2} : Finset V)) := by
  let ends (e : V × V) := ({e.1, e.2} : Finset V)
  let ok (M : Finset (V × V)) :=
    (∀ e ∈ M, H e.1 e.2) ∧ (M : Set (V × V)).PairwiseDisjoint ends
  let candidates := univ.filter ok
  have hmem (M) : M ∈ candidates ↔ ok M := by simp [candidates]
  have hempty : candidates.Nonempty := by
    refine ⟨∅, (hmem _).mpr ⟨by simp, ?_⟩⟩
    rw [coe_empty]
    exact Set.pairwiseDisjoint_empty
  obtain ⟨M, hgood, hmax⟩ := candidates.exists_max_image card hempty
  obtain ⟨hedge, hdisj⟩ := (hmem M).mp hgood
  refine ⟨M, hedge, hdisj, ?_⟩
  intro x y hxy hx
  by_contra hy
  have hout : (x, y) ∉ M := by
    intro h
    exact hx (mem_biUnion.mpr ⟨_, h, by simp⟩)
  have hins : ok (insert (x, y) M) := by
    constructor
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact hxy
      · exact hedge e he
    · rw [coe_insert]
      refine Set.pairwiseDisjoint_insert.mpr ⟨hdisj, ?_⟩
      intro e he _
      refine disjoint_left.mpr ?_
      intro z hz hze
      have hzM : z ∈ M.biUnion ends := mem_biUnion.mpr ⟨e, he, hze⟩
      simp [ends] at hz
      rcases hz with rfl | rfl
      · exact hx hzM
      · exact hy hzM
  have h := hmax _ ((hmem _).mpr hins)
  rw [card_insert_of_notMem hout] at h
  omega

/-- If a fraction at least `γ` of the vertices have degree at least `r`,
there is a matching with at least `min (r / 2) (γ * N / 2)` edges.
Only looplessness is needed, so this applies in particular to cross hub pairs. -/
theorem exists_cross_matching {H : V → V → Prop} {r γ : ℝ}
    (hne : ∀ x y, H x y → x ≠ y)
    (hd : γ * Fintype.card V ≤
      ((univ.filter fun x => r ≤ ((crossNeighbors H x).card : ℝ)).card : ℝ)) :
    ∃ M : Finset (V × V), (∀ e ∈ M, H e.1 e.2) ∧
      (M : Set (V × V)).PairwiseDisjoint (fun e => ({e.1, e.2} : Finset V)) ∧
      min (r / 2) (γ * Fintype.card V / 2) ≤ (M.card : ℝ) := by
  obtain ⟨M, hedge, hdisj, hcover⟩ := exists_matching_cover H
  refine ⟨M, hedge, hdisj, ?_⟩
  let ends (e : V × V) := ({e.1, e.2} : Finset V)
  let A := M.biUnion ends
  have hA : A.card = M.card * 2 := by
    calc
      _ = ∑ e ∈ M, (ends e).card := card_biUnion hdisj
      _ = ∑ _e ∈ M, 2 := sum_congr rfl fun e he =>
        card_pair_eq_two_iff.mpr (hne _ _ (hedge e he))
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
  have hcast : (A.card : ℝ) = M.card * (2 : ℝ) := by
    rw [hA, Nat.cast_mul, Nat.cast_ofNat]
  let D := univ.filter fun x => r ≤ ((crossNeighbors H x).card : ℝ)
  by_cases hs : D ⊆ A
  · refine (min_le_right _ _).trans ((div_le_iff₀ zero_lt_two).mpr ?_)
    rw [← hcast]
    exact hd.trans (Nat.cast_le.mpr (card_le_card hs))
  · obtain ⟨x, hx, hxa⟩ := Finset.not_subset.mp hs
    have hsub : crossNeighbors H x ⊆ A := by
      intro y hy
      exact hcover x y (mem_filter.mp hy).2 hxa
    refine (min_le_left _ _).trans ((div_le_iff₀ zero_lt_two).mpr ?_)
    rw [← hcast]
    exact (mem_filter.mp hx).2.trans (Nat.cast_le.mpr (card_le_card hsub))

end TFIMCKG
