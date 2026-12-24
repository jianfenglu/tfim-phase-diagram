module

public import TFIMCKG.NewResults.Transfer.Column
public import TFIMCKG.NewResults.Walls.Compare

/-!
# Monotonicity in the number of variable columns

Appendix K.3.4, L5635. After exposing the first column, its
interaction with the rest is a field on the new left edge. Every
such field is bounded above by the all-plus field. The same
positive first-column weights occur in both sums.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {h M w : ℕ} {K g : ℝ}

/-- Left field from any fixed exterior column. -/
def columnProfile (K : ℝ) (x : RodColumn h M)
    (v : GraphFKVertex (CylinderVertex w h) M) :=
  stripField K false v * spin (x v.1.2 v.2)

theorem columnProfile_le (hK : 0 ≤ K) (x : RodColumn h M) :
    columnProfile (w := w) K x ≤ stripField K false := by
  intro v
  exact mul_le_of_le_one_right (stripField_nonneg hK false v)
    (by cases x v.1.2 v.2 <;> norm_num [spin])

theorem columnProfile_plus (K : ℝ) :
    columnProfile (w := w) K (fixedColumn h M true) = stripField K false := by
  funext v
  simp [columnProfile,fixedColumn,spin]

theorem columnProfile_sum (K : ℝ) (x : RodColumn h M)
    (z : CylinderVertex (w+1) h → SlabTrace M) :
    (∑ v, columnProfile K x v * spin (Function.uncurry z v)) =
      columnPair K x (Function.curry z 0) := by
  have he (i : Fin (w+1)) : i.val = 0 ↔ i = 0 := by rw [Fin.ext_iff]; rfl
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_eq_single (0 : Fin (w+1))]
  · simp [columnProfile,stripField,columnPair,traceProduct,Function.uncurry,Function.curry]
  · intro i _ hi
    simp [columnProfile,stripField,he,hi]
  · simp

theorem openPartition_fieldLogZ (d : Boundary) (hd : d = .periodic → 3 ≤ h)
    (K g : ℝ) (x : RodColumn h M) (r : ℝ) (w : ℕ) :
    Real.log (openPartition (columnEnergy K g (seamStrength d K))
      (columnPair K) (columnPair K x) (columnField K r) w) =
    fieldLogZ (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (graphFKCoupling M (cylinderCoupling K 0 (seamStrength d K)) g)
        (columnProfile (w := w+1) K x + r • stripField K true) := by
  let e : (CylinderVertex (w+1) h → SlabTrace M) ≃ (Fin (w+1) → RodColumn h M) :=
    Equiv.curry (Fin (w+1)) (Fin h) (SlabTrace M)
  let u := (Equiv.curry (CylinderVertex (w+1) h) (Fin (M+1)) Bool).symm
  rw [openPartition,fieldLogZ,← e.sum_comp]
  congr 1
  refine Fintype.sum_equiv u _ _ fun z => ?_
  have hs := stripAction_exp d hd K g 0 r z
  rw [stripAction_eq_openEnergy d hd,columnField_zero,zero_smul,zero_add] at hs
  have he : openEnergy (columnEnergy K g (seamStrength d K)) (columnPair K)
        (columnPair K x) (columnField K r) (e z) =
      openEnergy (columnEnergy K g (seamStrength d K)) (columnPair K) 0 (columnField K r)
        (Function.curry z) + columnPair K x (Function.curry z 0) := by
    change openEnergy _ _ _ _ (Function.curry z) = _
    unfold openEnergy
    rw [Pi.zero_apply]
    ring
  rw [he,Real.exp_add,hs,← columnProfile_sum]
  change _ = disorderedIsingWeight _ _ _ _ (Function.uncurry z)
  simp only [disorderedIsingWeight,Pi.add_apply,add_mul,Finset.sum_add_distrib,Real.exp_add]
  ring

private theorem cross_of_log {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.log a - Real.log b ≤ Real.log c - Real.log d ↔ a*d ≤ c*b := by
  rw [show (Real.log a - Real.log b ≤ Real.log c - Real.log d) ↔
    (Real.log a + Real.log d ≤ Real.log c + Real.log b) by constructor <;> intro h <;> linarith, ← Real.log_mul ha.ne' hd.ne',
    ← Real.log_mul hc.ne' hb.ne',Real.log_le_log_iff (mul_pos ha hd) (mul_pos hc hb)]

theorem columnProfile_cross (d : Boundary) (hd : d = .periodic → 3 ≤ h)
    (hK : 0 ≤ K) (hg : 0 < g) (x : RodColumn h M) (w : ℕ) :
    let E := columnEnergy (h := h) (M := M) K g (seamStrength d K)
    let Z := fun u r => openPartition E (columnPair K) u (columnField K r) w
    Z (columnPair K x) 1 * Z (columnField K 1) (-1) ≤
      Z (columnField K 1) 1 * Z (columnPair K x) (-1) := by
  intro E Z
  have hp (u r) : 0 < Z u r := openPartition_pos _ _ _ _ _
  rw [← cross_of_log (hp _ _) (hp _ _) (hp _ _) (hp _ _)]
  have hs : columnField (h := h) (M := M) K 1 = columnPair K (fixedColumn h M true) :=
    (columnPair_fixed K true).symm
  rw [hs]
  dsimp only [Z,E]
  simp only [openPartition_fieldLogZ d hd,columnProfile_plus,one_smul,neg_one_smul]
  have hY : 0 ≤ seamStrength d K := by cases d; exact le_rfl; exact hK
  have hJ := graphFKCoupling_nonneg (V := CylinderVertex (w+1) h) M
    (cylinderCoupling (w := w+1) (h := h) K 0 (seamStrength d K)) g hg
    (cylinderCoupling_nonneg hK le_rfl hY)
  have hp' := stripField_nonneg (w := w+1) (h := h) (M := M) hK true
  have H := fieldLogZ_mixed_nonneg (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    _ 0 hJ (columnProfile_le hK x) (neg_le_self hp')
  simp only [zero_add] at H
  linarith only [H]

theorem stripWall_succ_le (d : Boundary) (hd : d = .periodic → 3 ≤ h)
    (hK : 0 ≤ K) (hg : 0 < g) (M w : ℕ) :
    stripWall d K g M (w+2) h ≤ stripWall d K g M (w+1) h := by
  let E := columnEnergy (h := h) (M := M) K g (seamStrength d K)
  have hp (n : ℕ) (r : ℝ) :
      0 < openPartition E (columnPair K) (columnField K 1) (columnField K r) n :=
    openPartition_pos _ _ _ _ _
  rw [stripWall_eq_openPartition d hd,stripWall_eq_openPartition d hd]
  dsimp only
  rw [cross_of_log (hp _ _) (hp _ _) (hp _ _) (hp _ _),
    openPartition_succ,openPartition_succ,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_assoc,mul_left_comm _ (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (columnProfile_cross d hd hK hg x w) (Real.exp_pos _).le

theorem stripWall_antitone (d : Boundary) (hd : d = .periodic → 3 ≤ h)
    (hK : 0 ≤ K) (hg : 0 < g) (M : ℕ) {j w : ℕ} (hj : 1 ≤ j) (hjw : j ≤ w) :
    stripWall d K g M w h ≤ stripWall d K g M j h := by
  induction w, hjw using Nat.le_induction with
  | base => exact le_rfl
  | succ w hjw ih =>
    cases w
    · omega
    · exact (stripWall_succ_le d hd hK hg M _).trans ih

end TFIMCKG
