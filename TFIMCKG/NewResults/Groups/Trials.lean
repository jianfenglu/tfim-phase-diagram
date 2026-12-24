module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Disjoint trials on chosen rods

Appendix J.3.3, pp. 124–125, L5017. A maximal disjoint family uses
a set of rods meeting every trial. Count incidences with these rods
to bound the number of trials lost to overlaps.
-/

public section
namespace TFIMCKG
open Finset
open scoped Classical

variable {I R : Type*} {s : Finset I} {A : I → Finset R}

private theorem exists_disjoint_rod_cover (hne : ∀ i ∈ s, (A i).Nonempty) :
    ∃ t ⊆ s, (t : Set I).PairwiseDisjoint A ∧
      ∀ i ∈ s, ∃ r ∈ t.biUnion A, r ∈ A i := by
  let C := s.powerset.filter fun t : Finset I => (t : Set I).PairwiseDisjoint A
  obtain ⟨t, hmax⟩ := C.exists_maximal <| filter_nonempty_iff.mpr
    ⟨∅, empty_mem_powerset _, by rw [coe_empty]; exact Set.pairwiseDisjoint_empty⟩
  simp only [C, mem_filter, mem_powerset] at hmax
  obtain ⟨ht, hd⟩ := hmax.1
  refine ⟨t, ht, hd, fun i hi => ?_⟩
  obtain ⟨r, hr⟩ := hne i hi
  by_contra hmiss
  have hout : i ∉ t := fun hit => hmiss ⟨r, subset_biUnion_of_mem A hit hr, hr⟩
  refine hmax.not_gt ?_ (ssubset_insert hout)
  rw [coe_insert]
  refine ⟨insert_subset hi ht, hd.insert fun j hj _ => disjoint_left.mpr ?_⟩
  exact fun x hxi hxj => hmiss ⟨x, subset_biUnion_of_mem A hj hxj, hxi⟩

/-- Trials of size at most `d` with at most `Δ` trials per used rod have
a disjoint subfamily losing a factor at most `d * Δ`. The multiplicative
form also covers the empty family without a positivity assumption. -/
theorem exists_disjoint_rod_trials {d : ℕ} {Δ : ℝ}
    (hne : ∀ i ∈ s, (A i).Nonempty) (hsize : ∀ i ∈ s, (A i).card ≤ d)
    (hdeg : ∀ r ∈ s.biUnion A, ((s.filter fun i => r ∈ A i).card : ℝ) ≤ Δ) :
    ∃ t ⊆ s, (t : Set I).PairwiseDisjoint A ∧ (s.card : ℝ) ≤ t.card * (d : ℝ) * Δ := by
  obtain ⟨t, ht, hd, hcover⟩ := exists_disjoint_rod_cover hne
  refine ⟨t, ht, hd, ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp only [subset_empty.mp ht, card_empty, Nat.cast_zero, zero_mul, le_refl]
  obtain ⟨r, hr⟩ := hne i hi
  have hΔ : 0 ≤ Δ := (Nat.cast_nonneg _).trans (hdeg r (subset_biUnion_of_mem A hi hr))
  calc
    _ ≤ ((t.biUnion A).card : ℝ) * Δ := by
      rw [← mul_one (s.card : ℝ), ← nsmul_eq_mul, ← nsmul_eq_mul]
      refine card_nsmul_le_card_nsmul (fun i r => r ∈ A i) ?_
        (fun r hr => hdeg r (biUnion_subset_biUnion_of_subset_left A ht hr))
      intro i hi
      obtain ⟨r, hrt, hri⟩ := hcover i hi
      rw [← Nat.cast_one, Nat.cast_le]
      exact card_pos.mpr ⟨r, mem_bipartiteAbove _ |>.mpr ⟨hrt, hri⟩⟩
    _ ≤ _ := by
      rw [← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (card_biUnion_le_card_mul t A d fun i hi => hsize i (ht hi))) hΔ

end TFIMCKG
