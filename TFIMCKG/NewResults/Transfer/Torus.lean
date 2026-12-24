module

public import TFIMCKG.NewResults.Transfer.Seam
public import TFIMCKG.NewResults.Transfer.Pin

/-!
# Transfer around a torus with prescribed spatial seams

Appendix I.1, p. 107, L4526–4531. Interchanging the spatial axes
leaves the time interactions intact. In the direction of the power
a negative seam reverses the last target column. Across that direction
a signed seam stays inside the diagonal factors of the transfer.
-/

public noncomputable section
namespace TFIMCKG

variable {w h M : ℕ}

private theorem cylinderLogZ_eq_log_sum (K g X Y : ℝ) (M w h : ℕ) :
    cylinderLogZ K g X Y M w h =
      Real.log (∑ z : CylinderVertex w h → SlabTrace M, Real.exp (cylinderAction K g X Y z)) := by
  let e := Equiv.curry (CylinderVertex w h) (Fin (M+1)) Bool
  rw [cylinderLogZ, fieldLogZ]
  refine congrArg Real.log (Eq.symm (Fintype.sum_equiv e.symm _ _ fun z => ?_))
  rw [cylinderAction_exp]
  simp only [disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one]
  rfl

/-- Exchange spatial axes together with their seam couplings. -/
theorem cylinderLogZ_swap (K g X Y : ℝ) (M w h : ℕ) :
    cylinderLogZ K g X Y M w h = cylinderLogZ K g Y X M h w := by
  rw [cylinderLogZ_eq_log_sum, cylinderLogZ_eq_log_sum]
  let e := Equiv.arrowCongr (Equiv.prodComm (Fin w) (Fin h)) (Equiv.refl (SlabTrace M))
  refine congrArg Real.log (Fintype.sum_equiv e _ _ fun z => congrArg Real.exp ?_)
  rw [cylinderAction_split, cylinderAction_split]
  have swap (F : Fin w → Fin h → ℝ) : (∑ i, ∑ j, F i j) = ∑ j, ∑ i, F i j := Finset.sum_comm
  simp only [swap]
  exact congrArg (· + _) (add_comm _ _)

private theorem cylinderLogZ_eq_log_sum_columns (K g X Y : ℝ) (M w h : ℕ) :
    cylinderLogZ K g X Y M w h = Real.log (∑ z : Fin w → RodColumn h M,
      Real.exp ((∑ i, columnEnergy K g Y (z i)) +
        ∑ i, columnPair (axialCoupling K X i) (z i) (z (finRotate w i)))) := by
  rw [cylinderLogZ_eq_log_sum]
  exact congrArg Real.log (Fintype.sum_equiv (Equiv.curry (Fin w) (Fin h) (SlabTrace M)) _ _
    fun z => congrArg Real.exp (cylinderAction_eq_columnEnergy K g X Y z))

private theorem cylinderLogZ_eq_log_sum_pow (hw : 1 ≤ w) (K g X Y : ℝ)
    (F : RodColumn h M → RodColumn h M)
    (hF : ∀ x, columnEnergy K g Y (F x) = columnEnergy K g Y x)
    (hJ : ∀ x y, columnPair X x y = columnPair K x (F y)) :
    cylinderLogZ K g X Y M w h =
      Real.log (∑ x, (cylinderTransfer K g Y h M ^ w) x (F x)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  rw [cylinderLogZ_eq_log_sum_columns, cylinderTransfer, ← sum_exp_eq_sum_openKernel_pow _ _ _ _ hF]
  refine congrArg Real.log (Finset.sum_congr rfl fun z _ => congrArg Real.exp ?_)
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  unfold axialCoupling
  split
  · exact hJ _ _
  · rfl

/-- The ordinary longitudinal seam closes the trace, for arbitrary transverse seam. -/
theorem cylinderLogZ_eq_log_trace (hw : 1 ≤ w) (K g Y : ℝ) (M h : ℕ) :
    cylinderLogZ K g K Y M w h = Real.log ((cylinderTransfer K g Y h M ^ w).trace) :=
  cylinderLogZ_eq_log_sum_pow hw K g K Y id (fun _ => rfl) (fun _ _ => rfl)

/-- The negative longitudinal seam inserts global spin reversal at the last step. -/
theorem cylinderLogZ_eq_log_reverse (hw : 1 ≤ w) (K g Y : ℝ) (M h : ℕ) :
    cylinderLogZ K g (-K) Y M w h =
      Real.log (∑ x, (cylinderTransfer K g Y h M ^ w) x (reverseColumn h M x)) := by
  refine cylinderLogZ_eq_log_sum_pow hw K g (-K) Y (reverseColumn h M)
    (columnEnergy_reverse K g Y) ?_
  intro x y
  simp only [columnPair, traceProduct, reverseColumn_apply, spin_not, neg_div, neg_mul, mul_neg]

/-- Doubling the periodic height by crossing the two sheets at its seam. -/
theorem sheetPartition_eq_trace_cylinderTransfer (hh : 1 ≤ h) (K g : ℝ) (M w : ℕ) :
    sheetPartition (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K K K) g) (transverseSwap w h M) 0 0 =
      (cylinderTransfer K g K w M ^ (h+h)).trace := by
  simpa only [zero_smul, add_zero, mul_zero, ite_self, Finset.sum_const_zero, cylinderTransfer]
    using sheetPartition_eq_trace_transverseSwap hh K g K M w 0 0

end TFIMCKG
