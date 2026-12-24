module

public import TFIMCKG.NewResults.Transfer.Pin
public import TFIMCKG.NewResults.Mask.Inequalities

/-!
# Aligned pressure and the two normalized pin transforms

K.3.1–2, L5570–5609. The mixed increment of like fields is bounded by
half the wall cost. A uniform reference for the strip gives the same
ratios as counting measure.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open Matrix

variable {w h M : ℕ} {K g : ℝ}

/-- The finite-strip interaction Ξ between two aligned fields. -/
def stripInteraction (K g : ℝ) (M w h : ℕ) :=
  stripLogZ .periodic K g M w h 1 1 + stripLogZ .periodic K g M w h 0 0 -
    2 * stripLogZ .periodic K g M w h 1 0

theorem stripInteraction_bounds (hK : 0 ≤ K) (hg : 0 < g)
    (hh : 3 ≤ h) (M w : ℕ) :
    0 ≤ stripInteraction K g M w h ∧
      2 * stripInteraction K g M w h ≤ stripWall .periodic K g M w h := by
  let F := stripLogZ .periodic K g M w h
  let s := graphFKSrc (M := M) (cylinderSrc (w := w) (h := h))
  let d := graphFKDst (M := M) (cylinderDst (w := w) (h := h))
  let J := graphFKCoupling (V := CylinderVertex w h) M
    (cylinderCoupling (w := w) (h := h) K 0 K) g
  let a := stripField (w := w) (h := h) (M := M) K false
  let r := stripField (w := w) (h := h) (M := M) K true
  have hJ : 0 ≤ J := graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK le_rfl hK)
  have ha : 0 ≤ a := stripField_nonneg hK _
  have hr : 0 ≤ r := stripField_nonneg hK _
  have hF (x y : ℝ) : F x y = fieldLogZ s d J (x • a + y • r) -
      Real.log (Fintype.card (CylinderVertex w h → SlabTrace M) : ℝ) :=
    stripLogZ_eq_fieldLogZ .periodic (fun _ => hh) K g M w x y
  change 0 ≤ F 1 1 + F 0 0 - 2 * F 1 0 ∧
    2 * (F 1 1 + F 0 0 - 2 * F 1 0) ≤ F 1 1 - F 1 (-1)
  have he : F 1 0 = F 0 1 := stripLogZ_swap _ _ _ _ _ _ _ _
  have hlo := fieldLogZ_mixed_nonneg s d J 0 hJ ha hr
  have hhi := fieldLogZ_add_sub_le s d hJ ha hr
  simp only [hF,one_smul,zero_smul,neg_one_smul,zero_add,add_zero,sub_eq_add_neg] at he hlo hhi ⊢
  constructor <;> linarith only [he,hlo,hhi]

theorem stripInteraction_eq_open (K g : ℝ) (hh : 3 ≤ h) (M w : ℕ) :
    let E := columnEnergy (h := h) (M := M) K g K
    let J := columnPair (h := h) (M := M) K
    let p := fixedColumn h M true
    stripInteraction K g M (w+1) h =
      Real.log (openPartition E J (J p) (J p) w) + Real.log (openPartition E J 0 0 w) -
        2 * Real.log (openPartition E J (J p) 0 w) := by
  intro E J p
  have hn : J p = columnField K 1 := columnPair_fixed K true
  rw [hn,stripInteraction]
  simp only [stripLogZ_eq_openPartition .periodic (fun _ => hh),columnField_zero,
    show seamStrength .periodic K = K from rfl,E,J]
  ring

namespace TransferSpectrum
variable (S : TransferSpectrum (cylinderTransfer K g K h M))

/-- Aligned and opposite entries normalized by the stationary pin mass. -/
def aligned : ℕ → ℝ :=
  columnTransform S.ratio (S.pinWeight (fixedColumn h M true) (fixedColumn h M false))

def opposed : ℕ → ℝ :=
  columnTransform S.ratio (S.crossWeight (fixedColumn h M true) (fixedColumn h M false))

theorem one_le_aligned (n : ℕ) : 1 ≤ S.aligned n :=
  one_le_columnTransform (fun i => (S.ratio_mem i).1) (S.pinWeight_nonneg _ _) n

theorem opposed_pos (n : ℕ) (hn : 1 ≤ n) : 0 < S.opposed n := by
  let p := fixedColumn h M true
  let q := fixedColumn h M false
  have hp (m : ℕ) : ∀ x y, 0 < (cylinderTransfer K g K h M ^ (m+1)) x y := by
    induction m with
    | zero =>
      intro x y
      rw [zero_add,pow_one]
      exact openKernel_pos _ _ x y
    | succ m ih =>
      intro x y
      rw [pow_succ,Matrix.mul_apply]
      exact Finset.sum_pos (fun i _ => mul_pos (ih x i) (openKernel_pos _ _ i y))
        Finset.univ_nonempty
  obtain _|m := n
  · omega
  have hpos := hp m p q
  rw [S.power_cross (cylinderTransfer_fixed_diag K g K h M)] at hpos
  exact pos_of_mul_pos_right hpos (mul_nonneg (pow_pos S.root_pos _).le (sq_nonneg _))

theorem scaled_aligned (w : ℕ) :
    let E := columnEnergy (h := h) (M := M) K g K
    let J := columnPair (h := h) (M := M) K
    let p := fixedColumn h M true
    Real.exp (E p / 2) * openPartition E J (J p) (J p) w * Real.exp (E p / 2) =
      S.root ^ (w+2) * S.vec p ^ 2 * S.aligned (w+2) :=
  (openPartition_both _ _ (columnPair_comm K) _ _ w).trans
    (S.power_pin (cylinderTransfer_fixed_diag K g K h M) _)

theorem scaled_opposed (w : ℕ) :
    let E := columnEnergy (h := h) (M := M) K g K
    let J := columnPair (h := h) (M := M) K
    let p := fixedColumn h M true
    let q := fixedColumn h M false
    Real.exp (E p / 2) * openPartition E J (J p) (J q) w * Real.exp (E p / 2) =
      S.root ^ (w+2) * S.vec p ^ 2 * S.opposed (w+2) := by
  intro E J p q
  have he : E p = E q := (columnEnergy_reverse K g K p).symm
  rw [he]
  conv_lhs => lhs; lhs; rw [← he]
  exact (openPartition_both E J (columnPair_comm K) p q w).trans
    (S.power_cross (cylinderTransfer_fixed_diag K g K h M) _)

theorem stripWall_eq (hh : 3 ≤ h) (w : ℕ) :
    stripWall .periodic K g M (w+1) h =
      Real.log (S.aligned (w+2)) - Real.log (S.opposed (w+2)) := by
  let E := columnEnergy (h := h) (M := M) K g K
  let J := columnPair (h := h) (M := M) K
  let p := fixedColumn h M true
  let q := fixedColumn h M false
  have he : stripWall .periodic K g M (w+1) h =
      Real.log (openPartition E J (J p) (J p) w) -
        Real.log (openPartition E J (J p) (J q) w) := by
    rw [show J p = columnField K 1 from columnPair_fixed K true,
      show J q = columnField K (-1) from columnPair_fixed K false]
    exact stripWall_eq_openPartition .periodic (fun _ => hh) _ _ _ _
  have hr : 0 < S.root ^ (w+2) * S.vec p ^ 2 :=
    mul_pos (pow_pos S.root_pos _) (sq_pos_of_pos (S.vec_pos _))
  have hp := Real.exp_pos (E p / 2)
  have hat := congrArg Real.log (S.scaled_aligned w)
  have hbt := congrArg Real.log (S.scaled_opposed w)
  have ha := openPartition_pos E J (J p) (J p) w
  have hb := openPartition_pos E J (J p) (J q) w
  rw [Real.log_mul (mul_pos hp ha).ne' hp.ne',Real.log_mul hp.ne' ha.ne',
    Real.log_mul hr.ne' (lt_of_lt_of_le zero_lt_one (S.one_le_aligned _)).ne'] at hat
  rw [Real.log_mul (mul_pos hp hb).ne' hp.ne',Real.log_mul hp.ne' hb.ne',
    Real.log_mul hr.ne' (S.opposed_pos _ (by omega)).ne'] at hbt
  rw [he]
  linarith only [hat,hbt]

end TransferSpectrum

end TFIMCKG
