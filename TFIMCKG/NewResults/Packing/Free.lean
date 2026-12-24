module

public import TFIMCKG.NewResults.Transfer.Extend
import TFIMCKG.NewResults.Mask.Signed
import Mathlib.Algebra.BigOperators.Fin

/-!
# Packing free strips into a periodic square

Appendix J.1.1, p. 118, L4839–4842. The free direction is the first
coordinate and the twist is on the second. Removing the bonds across
one interior cut splits both log partitions additively. Restoring the
bonds increases the loss due to the twist. The argument uses the same
mesh with `M+1` time labels on the two strips and the square.
-/

public noncomputable section
namespace TFIMCKG

variable {a b w h M : ℕ} {K g : ℝ}

/-- Suppress the horizontal bonds from column `a-1` to column `a`. -/
private def detachAt (a : ℕ) (J : CylinderEdge w h → ℝ) : CylinderEdge w h → ℝ
  | .inl (i,j) => if i.val + 1 = a then 0 else J (.inl (i,j))
  | .inr v => J (.inr v)

private theorem detachAt_bounds (hK : 0 ≤ K) (hg : 0 < g) (M a w h : ℕ) :
    let P := cylinderCoupling (w := w) (h := h) K 0 K
    let J := graphFKCoupling (V := CylinderVertex w h) M (detachAt a P) g
    0 ≤ J ∧ J ≤ graphFKCoupling M P g := by
  intro P J
  have hp (e : CylinderEdge w h) : 0 ≤ P e := cylinderCoupling_nonneg hK le_rfl hK e
  have hc (e) : 0 ≤ detachAt a P e ∧ detachAt a P e ≤ P e := by
    rcases e with ⟨i,j⟩ | v
    · rw [detachAt]
      split
      · exact ⟨le_rfl, hp _⟩
      · exact ⟨hp _, le_rfl⟩
    · exact ⟨hp (.inr v), le_rfl⟩
  refine ⟨graphFKCoupling_nonneg _ _ _ hg (fun e => (hc e).1), ?_⟩
  rintro (⟨e,t⟩ | v)
  · exact div_le_div_of_nonneg_right (hc e).2 (by positivity)
  · exact le_rfl

private theorem detachAt_signed (K g : ℝ) (M a w h : ℕ) :
    sheetSign (transverseSwap w h M) * graphFKCoupling M (detachAt a (cylinderCoupling K 0 K)) g =
      graphFKCoupling M (detachAt a (cylinderCoupling K 0 (-K))) g := by
  funext e
  rcases e with ⟨⟨i,j⟩|v,t⟩ | v
  · simp only [Pi.mul_apply, sheetSign, transverseSwap, Bool.false_eq_true, ite_false,
      one_mul, graphFKCoupling, detachAt, cylinderCoupling]
  · exact congrFun (transverseSwap_coupling K g 0 w h M) (.inl (.inr v,t))
  · exact congrFun (transverseSwap_coupling K g 0 w h M) (.inr v)

private theorem detachAt_pairs (K : ℝ) (z : Fin (a+b) → RodColumn h M) :
    (∑ i, columnPair (if i.val + 1 = a then 0 else axialCoupling K 0 i)
      (z i) (z (finRotate (a+b) i))) =
    (∑ i : Fin a, columnPair (axialCoupling K 0 i) (z (i.castAdd b))
      (z ((finRotate a i).castAdd b))) +
    ∑ j : Fin b, columnPair (axialCoupling K 0 j) (z (Fin.natAdd a j))
      (z (Fin.natAdd a (finRotate b j))) := by
  have hz (x y : RodColumn h M) : columnPair 0 x y = 0 := by
    simp [columnPair, traceProduct]
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · by_cases hi : i.val + 1 = a
    · simp only [Fin.val_castAdd, hi, ite_true, axialCoupling, hz]
    have hi₁ : i.val + 1 < a := by omega
    have hi₂ : i.val + 1 < a+b := by omega
    have hr : finRotate (a+b) (i.castAdd b) = (finRotate a i).castAdd b := by
      apply Fin.ext
      rw [finRotate_val_eq_mod, Fin.val_castAdd, Fin.val_castAdd, finRotate_val_eq_mod,
        Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂]
    simp only [Fin.val_castAdd, hi, ite_false, axialCoupling, hi₂.ne, hr]
  · have hcut : (Fin.natAdd a j).val + 1 ≠ a := by rw [Fin.val_natAdd]; omega
    have hc : axialCoupling K 0 (Fin.natAdd a j) = axialCoupling K 0 j := by
      simp only [axialCoupling, Fin.val_natAdd, Nat.add_assoc, Nat.add_right_inj]
    rw [ite_eq_right hcut, hc]
    by_cases hj : j.val + 1 = b
    · simp only [axialCoupling, hj, ite_true, hz]
    have hj₁ : j.val + 1 < b := by omega
    have hj₂ : a + j.val + 1 < a+b := by omega
    have hr : finRotate (a+b) (Fin.natAdd a j) = Fin.natAdd a (finRotate b j) := by
      apply Fin.ext
      rw [finRotate_val_eq_mod, Fin.val_natAdd, Fin.val_natAdd, finRotate_val_eq_mod,
        Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂, Nat.add_assoc]
    rw [hr]

private theorem detachAt_weight (K g Y : ℝ) (z : Fin (a+b) → RodColumn h M) :
    disorderedIsingWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (detachAt a (cylinderCoupling K 0 Y)) g) 0
      (Function.uncurry (Function.uncurry z)) =
    disorderedIsingWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K 0 Y) g) 0
      (Function.uncurry (Function.uncurry (fun i : Fin a => z (i.castAdd b)))) *
    disorderedIsingWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K 0 Y) g) 0
      (Function.uncurry (Function.uncurry (fun j : Fin b => z (Fin.natAdd a j)))) := by
  simp only [disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one]
  rw [← cylinderAction_exp, ← cylinderAction_exp, ← Real.exp_add, fkSpinWeight, ← Real.exp_sum]
  refine congrArg Real.exp ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type (α₁ := CylinderVertex (a+b) h)]
  simp only [Fintype.sum_prod_type (α₁ := Fin (a+b)) (α₂ := Fin h)]
  change (∑ i, columnPair (if i.val + 1 = a then 0 else axialCoupling K 0 i)
    (z i) (z (finRotate (a+b) i))) +
    (∑ i, ∑ j, traceProduct (axialCoupling K Y j) (z i j) (z i (finRotate h j))) +
    (∑ i, ∑ j, rodTimeAction g (z i j)) = _
  rw [detachAt_pairs, add_assoc, ← Finset.sum_add_distrib]
  change _ + (∑ i, columnEnergy K g Y (z i)) = _
  rw [Fin.sum_univ_add (fun i => columnEnergy K g Y (z i)),
    cylinderAction_eq_columnEnergy, cylinderAction_eq_columnEnergy]
  simp only [Function.uncurry_apply_pair]
  ring

private theorem detachAt_log (K g Y : ℝ) (M a b h : ℕ) :
    fieldLogZ (graphFKSrc (cylinderSrc (w := a+b) (h := h))) (graphFKDst cylinderDst)
      (graphFKCoupling M (detachAt a (cylinderCoupling K 0 Y)) g) 0 =
    cylinderLogZ K g 0 Y M a h + cylinderLogZ K g 0 Y M b h := by
  let e (n : ℕ) : (Fin n → RodColumn h M) ≃ SpinConfig (GraphFKVertex (CylinderVertex n h) M) :=
    (Equiv.curry (Fin n) (Fin h) (SlabTrace M)).symm.trans
      (Equiv.curry (CylinderVertex n h) (Fin (M+1)) Bool).symm
  let f := (Fin.appendEquiv (α := RodColumn h M) a b).symm
  rw [cylinderLogZ, cylinderLogZ, fieldLogZ, fieldLogZ, fieldLogZ,
    ← Real.log_mul (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)).ne'
      (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)).ne',
    ← (e (a+b)).sum_comp, ← (e a).sum_comp, ← (e b).sum_comp, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  exact congrArg Real.log (Fintype.sum_equiv f _ _ fun z => detachAt_weight K g Y z)

/-- The transverse seam loss is superadditive in the width of a free strip. -/
theorem seamLoss_free_add (hK : 0 ≤ K) (hg : 0 < g) (M a b h : ℕ) :
    seamLoss K g 0 M a h + seamLoss K g 0 M b h ≤ seamLoss K g 0 M (a+b) h := by
  obtain ⟨hJ, hJP⟩ := detachAt_bounds hK hg M a (a+b) h
  have hc := fieldLogZ_signed_ratio_antitone (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    hJ hJP (fun e => (abs_sheetSign (transverseSwap (a+b) h M) e).le)
  rw [transverseSwap_coupling, detachAt_signed, detachAt_log, detachAt_log] at hc
  rw [← neg_le_neg_iff, neg_add]
  simp only [seamLoss, neg_sub, sub_add_sub_comm]
  exact hc

/-- Finite-mesh packing in (J.1). Fit any number of full strips, widen
to include the unused columns, then restore the periodic wrap. -/
theorem seamLoss_free_pack (hK : 0 ≤ K) (hg : 0 < g) (M w n m : ℕ) (hm : w*m ≤ n) :
    m * seamLoss K g 0 M w n ≤ seamLoss K g K M n n := by
  have hmul (k : ℕ) : k * seamLoss K g 0 M w n ≤ seamLoss K g 0 M (w*k) n := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact seamLoss_nonneg hK hg le_rfl M _ n
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Nat.mul_succ]
      exact (add_le_add ih le_rfl).trans (seamLoss_free_add hK hg M (w*k) w n)
  exact (hmul m).trans (((seamLoss_free_mono hK hg M n) hm).trans (seamLoss_free_le hK hg M n n))

end TFIMCKG
