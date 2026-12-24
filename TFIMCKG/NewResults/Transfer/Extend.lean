module

public import TFIMCKG.NewResults.Transfer.Seam
import TFIMCKG.NewResults.Transfer.Growth
import TFIMCKG.NewResults.Mask.Signed

/-!
# Widening a free strip preserves the winding lower bound

Appendix J.3.6, p. 126, L5055 and J.4.2, p. 127, L5105. Remove the
links to the last column, leaving all its time and height bonds intact.
In the resulting graph the two log partitions split additively. Restoring
the links increases the loss due to the transverse sign change.
-/

public noncomputable section
namespace TFIMCKG

variable {w h M : ℕ} {K g : ℝ}

/-- Delete only the link to the last column, leaving the free wrap unchanged. -/
private def detachLast (J : CylinderEdge (w+1) h → ℝ) : CylinderEdge (w+1) h → ℝ
  | .inl (i,j) => if i.val + 1 = w then 0 else J (.inl (i,j))
  | .inr v => J (.inr v)

private theorem detachLast_bounds (hK : 0 ≤ K) (hg : 0 < g) (M w h : ℕ) :
    let P := cylinderCoupling (w := w+1) (h := h) K 0 K
    let J := graphFKCoupling (V := CylinderVertex (w+1) h) M (detachLast P) g
    0 ≤ J ∧ J ≤ graphFKCoupling M P g := by
  intro P J
  have hp (e : CylinderEdge (w+1) h) : 0 ≤ P e := cylinderCoupling_nonneg hK le_rfl hK e
  have hc (e : CylinderEdge (w+1) h) : 0 ≤ detachLast P e ∧ detachLast P e ≤ P e := by
    rcases e with ⟨i,j⟩ | v
    · rw [detachLast]
      split
      · exact ⟨le_rfl, hp _⟩
      · exact ⟨hp _, le_rfl⟩
    · exact ⟨hp (.inr v), le_rfl⟩
  refine ⟨graphFKCoupling_nonneg _ _ _ hg (fun e => (hc e).1), ?_⟩
  rintro (⟨e,u⟩ | v)
  · exact div_le_div_of_nonneg_right (hc e).2 (by positivity)
  · exact le_rfl

private theorem detachLast_signed (K g : ℝ) (M w h : ℕ) :
    sheetSign (transverseSwap (w+1) h M) *
      graphFKCoupling M (detachLast (cylinderCoupling K 0 K)) g =
        graphFKCoupling M (detachLast (cylinderCoupling K 0 (-K))) g := by
  funext e
  rcases e with ⟨⟨i,j⟩|v,u⟩ | v
  · simp only [Pi.mul_apply, sheetSign, transverseSwap, Bool.false_eq_true, ↓reduceIte,
      one_mul, graphFKCoupling, detachLast, cylinderCoupling]
  · exact congrFun (transverseSwap_coupling K g 0 (w+1) h M) (.inl (.inr v,u))
  · exact congrFun (transverseSwap_coupling K g 0 (w+1) h M) (.inr v)

private theorem columnPair_zero (x y : RodColumn h M) : columnPair 0 x y = 0 := by
  simp [columnPair, traceProduct]

private theorem detachLast_pairs (K : ℝ) (z : Fin (w+1) → RodColumn h M) :
    (∑ i, columnPair (if i.val + 1 = w then 0 else axialCoupling K 0 i)
      (z i) (z (finRotate (w+1) i))) =
    ∑ i : Fin w, columnPair (axialCoupling K 0 i) (z i.castSucc)
      (z (finRotate w i).castSucc) := by
  rw [Fin.sum_univ_castSucc]
  rw [show (if (Fin.last w).val + 1 = w then 0 else axialCoupling K 0 (Fin.last w)) = 0 by
    simp [axialCoupling], columnPair_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val + 1 = w
  · simp only [Fin.val_castSucc, hi, ↓reduceIte, axialCoupling, columnPair_zero]
  · have hl : i.val + 1 < w := by omega
    have he : i.val + 1 < w+1 := by omega
    have hs : (finRotate w i).castSucc = finRotate (w+1) i.castSucc := by
      apply Fin.ext
      rw [Fin.val_castSucc, finRotate_val_eq_mod, finRotate_val_eq_mod, Fin.val_castSucc,
        Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt he]
    simp only [Fin.val_castSucc, hi, ↓reduceIte, axialCoupling, he.ne, hs]

private theorem detachLast_weight (K g Y : ℝ) (z : Fin (w+1) → RodColumn h M) :
    disorderedIsingWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (detachLast (cylinderCoupling K 0 Y)) g) 0
      (Function.uncurry (Function.uncurry z)) =
    disorderedIsingWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K 0 Y) g) 0
      (Function.uncurry (Function.uncurry (fun _ : Fin 1 => z (Fin.last w)))) *
    disorderedIsingWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K 0 Y) g) 0
      (Function.uncurry (Function.uncurry (fun i : Fin w => z i.castSucc))) := by
  simp only [disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one]
  rw [← cylinderAction_exp, ← cylinderAction_exp, ← Real.exp_add, fkSpinWeight, ← Real.exp_sum]
  refine congrArg Real.exp ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type (α₁ := CylinderVertex (w+1) h)]
  simp only [Fintype.sum_prod_type (α₁ := Fin (w+1)) (α₂ := Fin h)]
  change (∑ i, columnPair (if i.val + 1 = w then 0 else axialCoupling K 0 i)
    (z i) (z (finRotate (w+1) i))) +
    (∑ i, ∑ j, traceProduct (axialCoupling K Y j) (z i j) (z i (finRotate h j))) +
    (∑ i, ∑ j, rodTimeAction g (z i j)) = _
  rw [detachLast_pairs, add_assoc, ← Finset.sum_add_distrib]
  change _ + (∑ i, columnEnergy K g Y (z i)) = _
  rw [Fin.sum_univ_castSucc (fun i => columnEnergy K g Y (z i)),
    cylinderAction_eq_columnEnergy, cylinderAction_eq_columnEnergy]
  simp only [Fin.sum_univ_one, show axialCoupling K 0 (0 : Fin 1) = 0 by
    simp [axialCoupling], columnPair_zero, add_zero, Function.uncurry_apply_pair]
  ring

private theorem detachLast_log (K g Y : ℝ) (M w h : ℕ) :
    fieldLogZ (graphFKSrc (cylinderSrc (w := w+1) (h := h))) (graphFKDst cylinderDst)
      (graphFKCoupling M (detachLast (cylinderCoupling K 0 Y)) g) 0 =
    cylinderLogZ K g 0 Y M 1 h + cylinderLogZ K g 0 Y M w h := by
  let e (n : ℕ) : (Fin n → RodColumn h M) ≃ SpinConfig (GraphFKVertex (CylinderVertex n h) M) :=
    (Equiv.curry (Fin n) (Fin h) (SlabTrace M)).symm.trans
      (Equiv.curry (CylinderVertex n h) (Fin (M+1)) Bool).symm
  let u := (Equiv.funUnique (Fin 1) (RodColumn h M)).symm.trans (e 1)
  let f := (Fin.snocEquiv (fun _ : Fin (w+1) => RodColumn h M)).symm
  rw [cylinderLogZ, cylinderLogZ, fieldLogZ, fieldLogZ, fieldLogZ,
    ← Real.log_mul (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)).ne'
      (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _)).ne',
    ← (e (w+1)).sum_comp, ← u.sum_comp, ← (e w).sum_comp, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  exact congrArg Real.log (Fintype.sum_equiv f _ _ fun z => detachLast_weight K g Y z)

private theorem seamLoss_free_succ (hK : 0 ≤ K) (hg : 0 < g) (M w h : ℕ) :
    seamLoss K g 0 M 1 h + seamLoss K g 0 M w h ≤ seamLoss K g 0 M (w+1) h := by
  obtain ⟨hJ, hJP⟩ := detachLast_bounds hK hg M w h
  have hc := fieldLogZ_signed_ratio_antitone (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    hJ hJP (fun e => (abs_sheetSign (transverseSwap (w+1) h M) e).le)
  rw [transverseSwap_coupling, detachLast_signed, detachLast_log, detachLast_log] at hc
  rw [← neg_le_neg_iff, neg_add]
  simp only [seamLoss, neg_sub, sub_add_sub_comm]
  exact hc

/-- At any finite time mesh the loss in log partition from reversing the
height seam increases weakly as the free strip widens. -/
theorem seamLoss_free_mono (hK : 0 ≤ K) (hg : 0 < g) (M h : ℕ) :
    Monotone (fun w => seamLoss K g 0 M w h) := by
  refine monotone_nat_of_le_succ fun w => ?_
  exact (le_add_of_nonneg_left (seamLoss_nonneg hK hg le_rfl M 1 h)).trans
    (seamLoss_free_succ hK hg M w h)

end TFIMCKG
