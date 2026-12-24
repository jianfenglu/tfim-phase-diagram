module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting centers by common neighbors

Appendix J.3.4, p. 125, L5021–L5026. Vertices of `W` need only supply
neighborhoods contained in `W`. We count incidences from each center to
its neighborhood, so neither symmetry nor connectedness is required.
-/

public section
namespace TFIMCKG
open scoped Classical
open Finset

variable {V : Type*} {W S : Finset V} {N : V → Finset V} {m : ℕ} {α : ℝ}

/-- Count incidences with vertices of `T`, weighting an incidence by its endpoint.
Weights one and incidence multiplicity give the first and second moments. -/
private theorem sum_center_incidences (S T : Finset V) (N : V → Finset V) (g : V → ℝ) :
    ∑ v ∈ T, ((S.filter fun u => v ∈ N u).card : ℝ) * g v =
      ∑ u ∈ S, ∑ v ∈ T ∩ N u, g v := by
  simpa only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
    using (sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
      (s := S) (t := T) (fun u v => v ∈ N u) (fun _ v => g v)).symm

/-- Both incidence bounds in J.3.4. Here `d v` counts how many centers have
`v` in their neighborhood. The off-diagonal term counts ordered pairs. -/
theorem center_incidence_bounds (hm : 0 < m) (hα : 0 < α) (hsize : W.card ≤ 4 * m)
    (hsub : ∀ u ∈ W, N u ⊆ W) (hdeg : ∀ u ∈ W, α * m ≤ ((N u).card : ℝ))
    (hS : S ⊆ W)
    (hsep : (S : Set V).Pairwise fun u w => ((N u ∩ N w).card : ℝ) < α ^ 2 / 8 * m) :
    let d (v : V) := ((S.filter fun u => v ∈ N u).card : ℝ)
    let r := (S.card : ℝ)
    r ^ 2 * α ^ 2 * m / 4 ≤ ∑ v ∈ W, d v ^ 2 ∧
      ∑ v ∈ W, d v ^ 2 ≤ 4 * r * m + r * (r - 1) * (α ^ 2 / 8) * m := by
  intro d r
  have hcard : (W.card : ℝ) ≤ 4 * m := by exact_mod_cast hsize
  have hcount (T : Finset V) :
      ∑ v ∈ T, d v = ∑ u ∈ S, ((T ∩ N u).card : ℝ) := by
    simpa only [mul_one, sum_const, nsmul_eq_mul] using
      sum_center_incidences S T N (fun _ => 1)
  constructor
  · have htotal : r * (α * m) ≤ ∑ v ∈ W, d v := by
      rw [hcount]
      calc
        _ = ∑ _u ∈ S, α * m := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun u hu => by
          rw [inter_eq_right.mpr (hsub u (hS hu))]
          exact hdeg u (hS hu)
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4 * m by positivity)
    calc
      _ = (r * (α * m)) ^ 2 := by ring
      _ ≤ (∑ v ∈ W, d v) ^ 2 := pow_le_pow_left₀ (by positivity) htotal 2
      _ ≤ (W.card : ℝ) * ∑ v ∈ W, d v ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _)
  · calc
      _ = ∑ u ∈ S, ∑ v ∈ W ∩ N u, d v := by
        simp_rw [sq]
        exact sum_center_incidences S W N d
      _ ≤ ∑ _u ∈ S, (4 * (m : ℝ) + (r - 1) * (α ^ 2 / 8 * m)) := by
        refine sum_le_sum fun u hu => ?_
        have hN := hsub u (hS hu)
        rw [inter_eq_right.mpr hN, hcount, ← add_sum_erase _ _ hu, inter_self]
        refine add_le_add ((Nat.cast_le.mpr (card_le_card hN)).trans hcard) ?_
        have herase : ((S.erase u).card : ℝ) = r - 1 := by
          rw [card_erase_of_mem hu, Nat.cast_sub (card_pos.mpr ⟨u, hu⟩), Nat.cast_one]
        rw [← herase, ← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun w hw =>
          (hsep hu (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm).le
      _ = _ := by rw [sum_const, nsmul_eq_mul]; dsimp [r]; ring

/-- Pairwise small overlaps force the number of centers to be bounded
independently of the size parameter `m`. -/
theorem card_contact_centers_le (hm : 0 < m) (hα : 0 < α) (hsize : W.card ≤ 4 * m)
    (hsub : ∀ u ∈ W, N u ⊆ W) (hdeg : ∀ u ∈ W, α * m ≤ ((N u).card : ℝ))
    (hS : S ⊆ W)
    (hsep : (S : Set V).Pairwise fun u w => ((N u ∩ N w).card : ℝ) < α ^ 2 / 8 * m) :
    (S.card : ℝ) ≤ 32 / α ^ 2 := by
  obtain ⟨hlo, hhi⟩ := center_incidence_bounds hm hα hsize hsub hdeg hS hsep
  rcases Nat.eq_zero_or_pos S.card with hzero | hpos
  · rw [hzero, Nat.cast_zero]
    positivity
  apply (le_div_iff₀ (sq_pos_of_pos hα)).mpr
  have hpm : 0 < (S.card : ℝ) * m := by positivity
  apply le_of_mul_le_mul_left _ hpm
  linarith only [hlo.trans hhi, mul_nonneg hpm.le (sq_nonneg α)]

/-- At any threshold `t`, a maximal family with overlaps below `t` covers
each noncenter by an overlap of at least `t`. -/
theorem exists_separated_contact_centers (W : Finset V) (N : V → Finset V) (t : ℝ) :
    ∃ S ⊆ W, (S : Set V).Pairwise (fun u w => ((N u ∩ N w).card : ℝ) < t) ∧
      ∀ v ∈ W, v ∉ S → ∃ u ∈ S, t ≤ ((N v ∩ N u).card : ℝ) := by
  let sep (u w : V) := ((N u ∩ N w).card : ℝ) < t
  let candidates := W.powerset.filter fun S : Finset V => (S : Set V).Pairwise sep
  have hmem (S : Finset V) : S ∈ candidates ↔ S ⊆ W ∧ (S : Set V).Pairwise sep := by
    simp only [candidates, mem_filter, mem_powerset]
  have hne : candidates.Nonempty := by
    refine ⟨∅, (hmem _).mpr ⟨empty_subset _, ?_⟩⟩
    rw [coe_empty]
    exact Set.pairwise_empty sep
  obtain ⟨S, hgood, hmax⟩ := exists_maximal hne
  obtain ⟨hS, hsep⟩ := (hmem S).mp hgood
  refine ⟨S, hS, hsep, ?_⟩
  intro v hv hvS
  by_contra h
  have hins : insert v S ∈ candidates := by
    refine (hmem _).mpr ⟨insert_subset hv hS, ?_⟩
    rw [coe_insert]
    refine hsep.insert fun u hu _ => ?_
    have hlt : sep v u := lt_of_not_ge fun hle => h ⟨u, hu, hle⟩
    exact ⟨hlt, by simpa only [sep, inter_comm (N u) (N v)] using hlt⟩
  exact hvS ((hmax hins (subset_insert v S) : insert v S ⊆ S) (mem_insert_self _ _))

/-- Bounded center cover at the common-neighbor threshold of J.3.4. -/
theorem exists_contact_centers (hm : 0 < m) (hα : 0 < α) (hsize : W.card ≤ 4 * m)
    (hsub : ∀ u ∈ W, N u ⊆ W) (hdeg : ∀ u ∈ W, α * m ≤ ((N u).card : ℝ)) :
    ∃ S ⊆ W, (S.card : ℝ) ≤ 32 / α ^ 2 ∧
      ∀ v ∈ W, v ∉ S → ∃ u ∈ S, α ^ 2 / 8 * m ≤ ((N v ∩ N u).card : ℝ) := by
  obtain ⟨S, hS, hsep, hcover⟩ := exists_separated_contact_centers W N (α ^ 2 / 8 * m)
  exact ⟨S, hS, card_contact_centers_le hm hα hsize hsub hdeg hS hsep, hcover⟩

end TFIMCKG
