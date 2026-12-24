module

public import TFIMCKG.NewResults.Local.Reserve

/-!
# A two-bridge cycle on a time mesh

Appendix J.9.2, pp. 139–140, L5379–5381. For a spatial bond with
distinct endpoints, insert two bridges at distinct times and toggle the
vertical edges between them on both rods. This preserves parity at every
space-time vertex and leaves every other rod unchanged.
-/

public section
namespace TFIMCKG.Wire

variable {R E : Type} [DecidableEq E] [DecidableEq R] {M : ℕ}
  (s d : E → R) (e : E) (i j : Fin (M+1))

/-- Two copies of the bond and the forward half-open interval on each rod. -/
@[expose] def band : GraphFKEdge R E M → Bool
  | .inl (f,t) => decide (f = e ∧ (t = i ∨ t = j))
  | .inr (r,t) => decide ((r = s e ∨ r = d e) ∧ i ≤ t ∧ t < j)

theorem band_space (f : E) (t : Fin (M+1)) :
    band s d e i j (.inl (f,t)) = true ↔ f = e ∧ (t = i ∨ t = j) := by
  simp only [band, decide_eq_true_eq]

theorem band_time (r : R) (t : Fin (M+1)) :
    band s d e i j (.inr (r,t)) = true → r = s e ∨ r = d e := by
  simp only [band, decide_eq_true_eq]
  exact And.left

private theorem interval_boundary (t : Fin (M+1)) (hij : i < j) :
    (if t = i ∨ t = j then (1 : ZMod 2) else 0) +
    (if i ≤ t ∧ t < j then 1 else 0) +
    (if i ≤ t - 1 ∧ t - 1 < j then 1 else 0) = 0 := by
  have hin : i ≤ t - 1 ∧ t - 1 < j ↔ i < t ∧ t ≤ j := by
    have hz : (0 : Fin (M+1)).val = 0 := rfl
    simp only [Fin.le_def, Fin.lt_def, Fin.coe_sub_one]
    split <;> omega
  simp only [hin]
  split_ifs <;> first | omega | decide

variable [Fintype R] [Fintype E]

/-- The rectangle has even incidence at all vertices of the periodic mesh. -/
theorem band_even (hne : s e ≠ d e) (hij : i < j) :
    binaryIncidence (graphFKSrc s) (graphFKDst d) (binaryBit ∘ band s d e i j) = 0 := by
  funext ⟨r,t⟩
  have hpred (u : Fin (M+1)) : u + 1 = t ↔ u = t - 1 := eq_sub_iff_add_eq.symm
  rw [binaryIncidence_apply, Finset.sum_filter, Finset.sum_filter,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, graphFKSrc, graphFKDst, Function.comp_apply,
    Prod.mk.injEq, hpred, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Fintype.sum_ite_eq', Pi.zero_apply]
  have space (p : E → R) :
      (∑ f, if p f = r then binaryBit (band s d e i j (.inl (f,t))) else 0) =
      if p e = r then binaryBit (band s d e i j (.inl (e,t))) else 0 := by
    rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
    intro f _ hf
    simp [binaryBit, band_space, hf]
  rw [space, space, add_add_add_comm, ← add_assoc]
  by_cases hs : r = s e
  · subst r
    simpa [binaryBit, band, hne.symm] using interval_boundary i j t hij
  by_cases hd : r = d e
  · subst r
    simpa [binaryBit, band, hne] using interval_boundary i j t hij
  simp [binaryBit, band, hs, hd, Ne.symm hs, Ne.symm hd]

end TFIMCKG.Wire
