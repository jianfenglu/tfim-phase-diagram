module

public import TFIMCKG.NewResults.Walls.Order
public import TFIMCKG.NewResults.Slab.Pair
import TFIMCKG.OrderedPinColumns

/-!
# Bond interpolation for the finite Ising log partition

For the finite GKS comparisons in Appendix K, pp. 146–147, L5533 and L5558,
the derivative along a bond direction is a weighted sum of spin correlations.
Nonnegative couplings are needed only for the order comparisons.
-/

public noncomputable section
namespace TFIMCKG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (s d : E → V)

/-- Specialize the pinned derivative to empty pin sets. Both the base coupling
and the increment can have arbitrary signs. -/
theorem hasDerivAt_fieldLogZ_bonds_zero (J W : E → ℝ) (t : ℝ) :
    HasDerivAt (fun r => fieldLogZ s d (fun e => J e + r * W e) 0)
      (∑ e, W e * disorderedIsingZeroTwoPoint s d (fun i => J i + t * W i) (s e) (d e)) t := by
  have hd := hasDerivAt_log_fkPinnedSpinPartition s d ∅ ∅ (Finset.disjoint_empty_left _) J W true t
  have hp (z : SpinConfig V) : fkPins ∅ ∅ true z := by simp [fkPins]
  rw [fkPinnedExpectation_directionalEnergy] at hd
  simp only [fkPinnedExpectation, fkPinnedSpinPartition, hp, ite_true] at hd
  -- The legacy pinned partition uses classical decidable equality.
  rw [Subsingleton.elim (fun a b : V => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq V)] at hd
  simp only [fieldLogZ, disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, one_mul, disorderedIsingZeroTwoPoint_eq_mean, disorderedLawMean,
    disorderedSpinNormalized, div_mul_eq_mul_div, ← Finset.sum_div, mul_comm (fkSpinWeight _ _ _ _)]
  exact hd

/-- A larger nonnegative increment on a larger ferromagnetic background
increases the log partition by at least as much. Compare the derivatives
at the same interpolation parameter. -/
theorem fieldLogZ_bonds_increment_mono {J P U W : E → ℝ}
    (hJ : 0 ≤ J) (hU : 0 ≤ U) (hJP : J ≤ P) (hUW : U ≤ W) :
    fieldLogZ s d (J + U) 0 - fieldLogZ s d J 0 ≤
      fieldLogZ s d (P + W) 0 - fieldLogZ s d P 0 := by
  have hd (t : ℝ) := (hasDerivAt_fieldLogZ_bonds_zero s d P W t).sub
    (hasDerivAt_fieldLogZ_bonds_zero s d J U t)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => hd r)
  have hbase (e : E) : 0 ≤ J e + t * U e :=
    add_nonneg (hJ e) (mul_nonneg ht.1.le (hU e))
  have hle (e : E) : J e + t * U e ≤ P e + t * W e :=
    add_le_add (hJP e) (mul_le_mul_of_nonneg_left (hUW e) ht.1.le)
  simp only [sub_zero, div_one, Pi.sub_apply, zero_mul, add_zero, one_mul] at he
  rw [sub_sub_sub_comm] at he
  refine sub_nonneg.mp (LE.le.trans_eq ?_ he)
  exact sub_nonneg.mpr (Finset.sum_le_sum fun e _ =>
    mul_le_mul (hUW e) (disorderedIsingZeroTwoPoint_mono s d hbase hle (s e) (d e))
      (disorderedIsingZeroTwoPoint_mem_unit s d hbase (s e) (d e)).1 ((hU e).trans (hUW e)))

theorem fieldLogZ_bonds_zero_mono {J P : E → ℝ} (hJ : 0 ≤ J) (hJP : J ≤ P) :
    fieldLogZ s d J 0 ≤ fieldLogZ s d P 0 := by
  have h := fieldLogZ_bonds_increment_mono s d hJ le_rfl le_rfl (sub_nonneg.mpr hJP)
  simpa only [add_zero, add_sub_cancel, sub_self, sub_nonneg] using h

theorem fieldLogZ_bonds_zero_supermodular {J P : E → ℝ} (hJ : 0 ≤ J) (hP : 0 ≤ P) :
    fieldLogZ s d J 0 + fieldLogZ s d P 0 ≤
      fieldLogZ s d (J ⊓ P) 0 + fieldLogZ s d (J ⊔ P) 0 := by
  have h := fieldLogZ_bonds_increment_mono s d (le_inf hJ hP)
    (sub_nonneg.mpr (inf_le_left : J ⊓ P ≤ J)) inf_le_right le_rfl
  have hsup : P + (J - (J ⊓ P)) = J ⊔ P := by
    rw [← add_sub_assoc, add_comm P, ← inf_add_sup J P, add_sub_cancel_left]
  rw [add_sub_cancel, hsup] at h
  linarith only [h]

end TFIMCKG
