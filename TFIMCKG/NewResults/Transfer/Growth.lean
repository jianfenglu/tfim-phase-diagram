module

public import TFIMCKG.NewResults.Transfer.Width
import TFIMCKG.NewResults.Mask.Lattice
import TFIMCKG.NewResults.Mask.Signed

/-!
# Growth from an all-plus exterior column

Appendix K.3.2, p. 149, L5607. Compare the growth of an open strip
from two exterior columns. The exterior spins give signs on ghost
edges. Attaching the last column increases only ordinary bonds, so
the signed-to-ordinary partition ratio decreases.
-/

public noncomputable section
namespace TFIMCKG

variable {w h M : ℕ} {K g : ℝ}

/-- On a strip of width `w+2`, leave the last column internally intact
and retain just the first `w` longitudinal interactions. -/
private def detachedCoupling (K : ℝ) : CylinderEdge (w+2) h → ℝ
  | .inl (i, _) => if i.val < w then K else 0
  | .inr (_, j) => axialCoupling K K j

private theorem detachedCoupling_bounds (hK : 0 ≤ K) (hg : 0 < g) (w h M : ℕ) :
    let J := graphFKCoupling (V := CylinderVertex (w+2) h) M
      (detachedCoupling (w := w) (h := h) K) g
    0 ≤ J ∧ J ≤ graphFKCoupling M (cylinderCoupling K 0 K) g := by
  constructor
  · apply graphFKCoupling_nonneg _ _ _ hg
    rintro (⟨i, j⟩ | ⟨i, j⟩)
    · simp only [detachedCoupling]
      split <;> first | exact hK | exact le_rfl
    · simpa only [detachedCoupling, axialCoupling, ite_self] using hK
  · rintro (⟨e, t⟩ | v)
    · apply div_le_div_of_nonneg_right _ (by positivity)
      rcases e with ⟨i, j⟩ | ⟨i, j⟩
      · simp only [detachedCoupling, cylinderCoupling, axialCoupling]
        split <;> split <;> first | exact le_rfl | exact hK | omega
      · exact le_rfl
    · exact le_rfl

private theorem detached_longitudinal (K : ℝ) (z : Fin (w+2) → RodColumn h M) :
    (∑ i : Fin (w+2), columnPair (if i.val < w then K else 0)
      (z i) (z (finRotate (w+2) i))) =
      ∑ i : Fin w, columnPair K (z i.castSucc.castSucc) (z i.succ.castSucc) := by
  have hz (x y : RodColumn h M) : columnPair 0 x y = 0 := by
    simp [columnPair, traceProduct]
  have hs (i : Fin w) : finRotate (w+2) i.castSucc.castSucc = i.succ.castSucc := by
    rw [Fin.castSucc_succ]
    exact finRotate_of_lt i.castSucc.isLt
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp [hs, hz]

private theorem detached_weight (K g : ℝ) (x : RodColumn h M)
    (z : CylinderVertex (w+2) h → SlabTrace M) :
    let E := columnEnergy (h := h) (M := M) K g K
    let y := Function.curry z
    disorderedIsingWeight (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (graphFKCoupling M (detachedCoupling K) g) (columnProfile K x)
        (Function.uncurry z) =
      Real.exp (E (y (Fin.last (w+1)))) *
        Real.exp (openEnergy E (columnPair K) (columnPair K x) 0
          (fun i : Fin (w+1) => y i.castSucc)) := by
  intro E y
  rw [disorderedIsingWeight, columnProfile_sum, fkSpinWeight, ← Real.exp_sum,
    Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type (α₁ := CylinderVertex (w+2) h), ← Real.exp_add, ← Real.exp_add]
  refine congrArg Real.exp ?_
  change ((∑ e : CylinderEdge (w+2) h,
    traceProduct (detachedCoupling K e) (z (cylinderSrc e)) (z (cylinderDst e))) +
      ∑ i, rodTimeAction g (z i)) + columnPair K x (y 0) = _
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type (α₁ := Fin (w+2)) (α₂ := Fin h)]
  change ((∑ i : Fin (w+2), columnPair (if i.val < w then K else 0)
      (y i) (y (finRotate (w+2) i))) +
    (∑ i, ∑ j, traceProduct (axialCoupling K K j) (y i j) (y i (finRotate h j))) +
    (∑ i, ∑ j, rodTimeAction g (y i j))) + columnPair K x (y 0) = _
  rw [detached_longitudinal, add_assoc _ _ (∑ i, ∑ j, rodTimeAction g (y i j)),
    ← Finset.sum_add_distrib]
  change _ + (∑ i, E (y i)) + _ = _
  rw [Fin.sum_univ_castSucc (fun i => E (y i)), openEnergy, Pi.zero_apply, add_zero,
    Fin.castSucc_zero]
  ring

private theorem detached_log (K g : ℝ) (x : RodColumn h M) (w : ℕ) :
    let E := columnEnergy (h := h) (M := M) K g K
    fieldLogZ (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (graphFKCoupling M (detachedCoupling (w := w) K) g) (columnProfile K x) =
      Real.log (∑ y, Real.exp (E y)) +
        Real.log (openPartition E (columnPair K) (columnPair K x) 0 w) := by
  intro E
  let e := (Equiv.curry (CylinderVertex (w+2) h) (Fin (M+1)) Bool)
  let f := (Equiv.curry (Fin (w+2)) (Fin h) (SlabTrace M)).trans
    (Fin.snocEquiv (fun _ : Fin (w+2) => RodColumn h M)).symm
  have hp : 0 < ∑ y, Real.exp (E y) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [← Real.log_mul hp.ne' (openPartition_pos _ _ _ _ _).ne', fieldLogZ, openPartition,
    ← e.symm.sum_comp, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact congrArg Real.log (Fintype.sum_equiv f _ _ fun z => detached_weight K g x z)

private theorem full_log (hh : 3 ≤ h) (K g : ℝ) (x : RodColumn h M) (w : ℕ) :
    fieldLogZ (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (graphFKCoupling M (cylinderCoupling K 0 K) g) (columnProfile (w := w+1) K x) =
      Real.log (openPartition (columnEnergy K g K) (columnPair K) (columnPair K x) 0 w) := by
  simpa only [columnField_zero, zero_smul, add_zero, seamStrength, ite_true] using
    (openPartition_fieldLogZ .periodic (fun _ => hh) K g x 0 w).symm

/-- Only the ghost bonds change sign when the exterior column changes. -/
private theorem profile_sign (I : Type) (K : ℝ) (x : RodColumn h M) (w : ℕ) :
    ∃ σ : I ⊕ GraphFKVertex (CylinderVertex w h) M → ℝ,
      (∀ e, |σ e| ≤ 1) ∧ ∀ J : I → ℝ,
        σ * Sum.elim J (columnProfile (w := w) K (fixedColumn h M true)) =
          Sum.elim J (columnProfile K x) := by
  refine ⟨Sum.elim (fun _ => 1) (fun v => spin (x v.1.2 v.2)), ?_, ?_⟩
  · rintro (e | v)
    · simp
    · cases hv : x v.1.2 v.2 <;> norm_num [hv, spin]
  · intro J
    rw [columnProfile_plus]
    funext e
    cases e with
    | inl i => exact one_mul _
    | inr v => exact mul_comm _ _

private theorem initial_le (hK : 0 ≤ K) (hg : 0 < g) (hh : 3 ≤ h) (x : RodColumn h M) :
    let E := columnEnergy (h := h) (M := M) K g K
    openPartition E (columnPair K) (columnPair K x) 0 0 ≤
      openPartition E (columnPair K) (columnPair K (fixedColumn h M true)) 0 0 := by
  intro E
  let P := graphFKCoupling (V := CylinderVertex 1 h) M
    (cylinderCoupling (w := 1) (h := h) K 0 K) g
  have hP : 0 ≤ P := graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK le_rfl hK)
  have hp : 0 ≤ columnProfile (w := 1) K (fixedColumn h M true) := by
    rw [columnProfile_plus]
    exact stripField_nonneg hK false
  obtain ⟨σ, hσ, hs⟩ := profile_sign (GraphFKEdge (CylinderVertex 1 h) (CylinderEdge 1 h) M) K x 1
  have H := fieldLogZ_signed_le (ghostFieldGraphSrc (graphFKSrc cylinderSrc) id)
    (ghostFieldGraphDst (graphFKDst cylinderDst)) (Sum.const_le_elim_iff.mpr ⟨hP, hp⟩) hσ
  rw [hs, fieldLogZ_ghostFieldGraph, fieldLogZ_ghostFieldGraph, add_le_add_iff_left] at H
  rw [← Real.log_le_log_iff (openPartition_pos _ _ _ _ _) (openPartition_pos _ _ _ _ _),
    ← full_log hh, ← full_log hh]
  exact H

private theorem attach_le (hK : 0 ≤ K) (hg : 0 < g) (hh : 3 ≤ h)
    (x : RodColumn h M) (w : ℕ) :
    let E := columnEnergy (h := h) (M := M) K g K
    let Z (n : ℕ) (y : RodColumn h M) := openPartition E (columnPair K) (columnPair K y) 0 n
    let p := fixedColumn h M true
    Z (w+1) x * Z w p ≤ Z w x * Z (w+1) p := by
  intro E Z p
  obtain ⟨hJ, hJP⟩ := detachedCoupling_bounds hK hg w h M
  have hp : 0 ≤ columnProfile (w := w+2) K (fixedColumn h M true) := by
    rw [columnProfile_plus]
    exact stripField_nonneg hK false
  obtain ⟨σ, hσ, hs⟩ := profile_sign
    (GraphFKEdge (CylinderVertex (w+2) h) (CylinderEdge (w+2) h) M) K x (w+2)
  have H := fieldLogZ_signed_ratio_antitone (ghostFieldGraphSrc (graphFKSrc cylinderSrc) id)
    (ghostFieldGraphDst (graphFKDst cylinderDst)) (Sum.const_le_elim_iff.mpr ⟨hJ, hp⟩)
    (Sum.elim_le_elim_iff.mpr ⟨hJP, le_rfl⟩) hσ
  simp only [hs, fieldLogZ_ghostFieldGraph, add_sub_add_left_eq_sub] at H
  rw [full_log hh, full_log hh, detached_log, detached_log, add_sub_add_left_eq_sub] at H
  have hz (n y) : 0 < Z n y := openPartition_pos _ _ _ _ _
  rw [← div_le_div_iff₀ (hz (w+1) p) (hz w p),
    ← Real.log_le_log_iff (div_pos (hz _ _) (hz _ _)) (div_pos (hz _ _) (hz _ _)),
    Real.log_div (hz _ _).ne' (hz _ _).ne', Real.log_div (hz _ _).ne' (hz _ _).ne']
  exact H

/-- At each finite mesh, extending the free end by one column gives
the largest growth factor at the constant-plus exterior column. -/
theorem column_growth_allPlus (hK : 0 ≤ K) (hg : 0 < g) (hh : 3 ≤ h)
    (x : RodColumn h M) (n : ℕ) :
    let E := columnEnergy (h := h) (M := M) K g K
    let J := columnPair (h := h) (M := M) K
    let p := fixedColumn h M true
    let T := openKernel E J
    let v := openEnd E 0
    let F (k : ℕ) := (T ^ k).mulVec v
    F (n+1) x * F n p ≤ F n x * F (n+1) p := by
  intro E J p T v F
  have hF (k : ℕ) (y : RodColumn h M) :
      F (k+1) y = Real.exp (E y / 2) * openPartition E J (J y) 0 k :=
    (openPartition_left E J 0 y k).symm
  have hp := mul_pos (Real.exp_pos (E x / 2)) (Real.exp_pos (E p / 2))
  cases n with
  | zero =>
    have h₀ (y : RodColumn h M) : F 0 y = Real.exp (E y / 2) := by
      simp only [F, pow_zero, Matrix.one_mulVec, v, openEnd, Pi.zero_apply, add_zero]
    rw [hF, hF, h₀, h₀, mul_right_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (initial_le hK hg hh x) hp.le
  | succ n =>
    rw [hF, hF, hF, hF, mul_mul_mul_comm,
      mul_mul_mul_comm (Real.exp _) _ (Real.exp _) _]
    exact mul_le_mul_of_nonneg_left (attach_le hK hg hh x n) hp.le

end TFIMCKG
