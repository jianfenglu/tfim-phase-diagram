module

public import TFIMCKG.SpinCutSupport
public import Mathlib.Logic.Equiv.Fin.Basic
import TFIMCKG.SpinCutGeometry
import TFIMCKG.DisorderedLatticeMetric
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Row-by-row erasure of the whole square, p. 157, L5799–L5801. -/

public section

namespace TFIMCKG

/-- The first `k` sites of the square in row-major order. -/
@[expose] def erasureSites (L k : ℕ) : Finset (Site L) :=
  Finset.univ.filter fun i => (finProdFinEquiv i).val < k

variable {L k : ℕ}

@[simp] theorem mem_erasureSites {i : Site L} :
    i ∈ erasureSites L k ↔ (finProdFinEquiv i).val < k := by
  simp only [erasureSites, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem erasureSites_zero (L : ℕ) : erasureSites L 0 = ∅ := by
  ext i
  simp only [mem_erasureSites, Nat.not_lt_zero, Finset.notMem_empty]

@[simp] theorem erasureSites_full (L : ℕ) : erasureSites L (L * L) = Finset.univ := by
  ext i
  exact mem_erasureSites.trans (iff_of_true (finProdFinEquiv i).isLt (Finset.mem_univ _))

theorem erasureSites_succ (hk : k < L * L) :
    erasureSites L (k + 1) = insert (finProdFinEquiv.symm ⟨k, hk⟩) (erasureSites L k) := by
  ext i
  rw [mem_erasureSites, Finset.mem_insert, mem_erasureSites, Equiv.eq_symm_apply,
    Fin.ext_iff, Nat.lt_succ_iff_lt_or_eq, or_comm]

theorem erasureSites_next_notMem (hk : k < L * L) :
    finProdFinEquiv.symm ⟨k, hk⟩ ∉ erasureSites L k := by
  rw [mem_erasureSites, Equiv.apply_symm_apply]
  exact lt_irrefl k

private theorem erasure_row (i : Site L) : (finProdFinEquiv i).val / L = i.1.val :=
  congrArg (fun j : Site L => j.1.val) (finProdFinEquiv.symm_apply_apply i)

/-- A crossing either meets the current row or wraps through row zero. -/
private theorem erasure_crossing_row {b : Boundary} {e : Finset (Site L)}
    (he : e ∈ spinCrossingBonds (bonds L b) (erasureSites L k)) :
    ∃ i ∈ e, i.1.val = 0 ∨ i.1.val = k / L := by
  obtain ⟨he, hin⟩ := Finset.mem_filter.mp he
  obtain ⟨he, hout⟩ := Finset.mem_filter.mp he
  obtain ⟨x, hx, hxk⟩ := Finset.not_subset.mp hin
  obtain ⟨y, hy, hyk⟩ := Finset.not_subset.mp hout
  have hxle : x.1.val ≤ k / L := by
    rw [← erasure_row x]
    exact Nat.div_le_div_right (mem_erasureSites.mp (Finset.notMem_compl.mp hxk)).le
  have hyle : k / L ≤ y.1.val := by
    rw [← erasure_row y]
    exact Nat.div_le_div_right (le_of_not_gt (mt mem_erasureSites.mpr hyk))
  have h := disorderedEdge_distance_step b x e he x hx y hy
  rw [disorderedLatticeDistance_self] at h
  have hd : disorderedCoordinateDistance b x.1 y.1 ≤ 1 := (Nat.le_add_right _ _).trans h
  by_cases hx' : x.1.val = 0 ∨ x.1.val = k / L
  · exact ⟨x, hx, hx'⟩
  refine ⟨y, hy, Or.inr ?_⟩
  cases b <;> simp only [disorderedCoordinateDistance, Nat.dist, min_le_iff] at hd <;> omega

/-- Uniform linear cost of the prefix cut for both boundary conditions. -/
theorem card_spinCrossingBonds_erasureSites_le (b : Boundary) (hk : k ≤ L * L) :
    (spinCrossingBonds (bonds L b) (erasureSites L k)).card ≤ 16 * L := by
  rcases hk.eq_or_lt with rfl | hk
  · simp [erasureSites_full, spinCrossingBonds]
  let r : Fin L := (finProdFinEquiv.symm (⟨k, hk⟩ : Fin (L * L))).1
  let z : Fin L := ⟨0, Nat.zero_lt_of_lt r.isLt⟩
  let S : Finset (Site L) := ({z, r} : Finset (Fin L)) ×ˢ Finset.univ
  have hS : S.card ≤ 2 * L := by
    unfold S
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ Finset.card_le_two
  let E := fun i : Site L => (bonds L b).filter fun e => i ∈ e
  have hsub : spinCrossingBonds (bonds L b) (erasureSites L k) ⊆ S.biUnion E := by
    intro e he
    obtain ⟨i, hi, hrow⟩ := erasure_crossing_row he
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, hi⟩⟩
    rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
    exact hrow
  calc
    _ ≤ (S.biUnion E).card := Finset.card_le_card hsub
    _ ≤ S.card * 4 := Finset.card_biUnion_le_card_mul S E 4
      (fun i _ => card_tfim_bonds_at_site_le_four b i)
    _ ≤ 16 * L := by omega

end TFIMCKG
