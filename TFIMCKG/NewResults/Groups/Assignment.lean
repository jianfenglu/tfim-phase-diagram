module

public import TFIMCKG.NewResults.Groups.Centers
public import TFIMCKG.NewResults.Quantile.Anchor
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

/-!
# Assigning vertices to centers after removing low vertices

Appendix J.3.4, p. 125, L5021–L5026. The assignment fixes every center,
so each class contains its center. In the cross-contact graph removing
at most `m / 200` low vertices leaves degree at least `m / 200`.
-/

public section
namespace TFIMCKG
open scoped Classical
open Finset

variable {V : Type*} {W : Finset V} {N : V → Finset V} {m : ℕ} {α : ℝ}

/-- Every noncenter shares at least `α ^ 2 / 8 * m` neighbors with its assigned
center. The construction also works for empty `W`, with no inhabitedness assumption. -/
theorem exists_contact_center_assignment (hm : 0 < m) (hα : 0 < α)
    (hsize : W.card ≤ 4 * m) (hsub : ∀ u ∈ W, N u ⊆ W)
    (hdeg : ∀ u ∈ W, α * m ≤ ((N u).card : ℝ)) :
    ∃ S ⊆ W, (S.card : ℝ) ≤ 32 / α ^ 2 ∧ ∃ f : V → V,
      (∀ u ∈ S, f u = u) ∧ (∀ v ∈ W, f v ∈ S) ∧
      ∀ v ∈ W \ S, α ^ 2 / 8 * m ≤ ((N v ∩ N (f v)).card : ℝ) := by
  obtain ⟨S, hS, hcard, hcover⟩ := exists_contact_centers hm hα hsize hsub hdeg
  let f (v : V) := if h : v ∈ W \ S then
      (hcover v (mem_sdiff.mp h).1 (mem_sdiff.mp h).2).choose else v
  have hfix (u) (hu : u ∈ S) : f u = u :=
    dite_eq_right fun h => (mem_sdiff.mp h).2 hu
  have hassign (v) (hv : v ∈ W \ S) :
      f v ∈ S ∧ α ^ 2 / 8 * m ≤ ((N v ∩ N (f v)).card : ℝ) := by
    unfold f
    rw [dite_eq_left hv]
    exact (hcover v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2).choose_spec
  refine ⟨S, hS, hcard, f, hfix, ?_, fun v hv => (hassign v hv).2⟩
  intro v hv
  by_cases h : v ∈ S
  · exact (hfix v h).symm ▸ h
  · exact (hassign v (mem_sdiff.mpr ⟨hv, h⟩)).1

variable [Fintype V] {E : V → V → Prop}

/-- A vertex outside the low set had cross degree at least `m / 100`.
Deleting all low vertices can remove at most half this lower bound. -/
theorem cross_degree_after_removing_low (hlow : (lowVertices m E).card * 200 ≤ m)
    {v : V} (hv : v ∉ lowVertices m E) :
    (1 / 200 : ℝ) * m ≤ ((crossNeighbors E v \ lowVertices m E).card : ℝ) := by
  have hd : m ≤ (crossNeighbors E v).card * 100 :=
    le_of_not_gt fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hdrop := card_le_card_sdiff_add_card (s := crossNeighbors E v) (t := lowVertices m E)
  have hnat : m ≤ (crossNeighbors E v \ lowVertices m E).card * 200 := by omega
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by norm_num)]
  exact_mod_cast hnat

/-- The center assignment on the remaining cross-contact graph, with the
fixed choice `α = 1 / 200`. The size premise is the upper bound for both
families together, before deleting any vertices. -/
theorem exists_cross_center_assignment (hm : 0 < m) (hsize : Fintype.card V ≤ 4 * m)
    (hlow : (lowVertices m E).card * 200 ≤ m) :
    let W := univ \ lowVertices m E
    let N (v : V) := crossNeighbors E v \ lowVertices m E
    let α : ℝ := 1 / 200
    ∃ S ⊆ W, (S.card : ℝ) ≤ 32 / α ^ 2 ∧ ∃ f : V → V,
      (∀ u ∈ S, f u = u) ∧ (∀ v ∈ W, f v ∈ S) ∧
      ∀ v ∈ W \ S, α ^ 2 / 8 * m ≤ ((N v ∩ N (f v)).card : ℝ) := by
  intro W N α
  have hsub (u) (_ : u ∈ W) : N u ⊆ W :=
    sdiff_subset_sdiff_left _ (subset_univ _)
  exact exists_contact_center_assignment hm (show 0 < α by norm_num [α])
    ((card_le_univ W).trans hsize) hsub
    fun _ hu => cross_degree_after_removing_low hlow (mem_sdiff.mp hu).2

end TFIMCKG
