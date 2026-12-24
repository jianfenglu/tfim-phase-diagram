module

public import TFIMCKG.NewResults.Transfer.Open

/-!
# The finite column transfer of a physical strip

The sign at the transverse seam changes only the diagonal weights.
The state space is all trajectories of one column with counting
measure. The time interactions are included in the diagonal weights.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {h w M : ℕ}

abbrev RodColumn (h M : ℕ) := Fin h → SlabTrace M

/-- Internal energy including a transverse seam of strength Y. -/
def columnEnergy (K g Y : ℝ) (x : RodColumn h M) :=
  (∑ j, traceProduct (axialCoupling K Y j) (x j) (x (finRotate h j))) +
    ∑ j, rodTimeAction g (x j)

def columnPair (K : ℝ) (x y : RodColumn h M) :=
  ∑ j, traceProduct K (x j) (y j)

def columnField (K a : ℝ) (x : RodColumn h M) :=
  ∑ j, traceField K (x j) * a

def fixedColumn (h M : ℕ) (p : Bool) : RodColumn h M := fun _ _ => p

theorem columnPair_comm (K : ℝ) (x y : RodColumn h M) : columnPair K x y = columnPair K y x :=
  Finset.sum_congr rfl fun _ _ => traceProduct_comm _ _ _

theorem columnPair_fixed (K : ℝ) (p : Bool) :
    columnPair K (fixedColumn h M p) = columnField (h := h) (M := M) K (spin p) := by
  funext y
  rw [columnPair_comm]
  simp only [columnPair,columnField,traceProduct,fixedColumn,traceField,Finset.sum_mul]

@[simp] theorem columnField_zero (K : ℝ) : columnField (h := h) (M := M) K 0 = 0 := by
  funext y
  simp [columnField]

theorem openKernel_posSemidef_columnPair {K : ℝ} (hK : 0 ≤ K) (E : RodColumn h M → ℝ) :
    (openKernel E (columnPair K)).PosSemidef := by
  let v (x : RodColumn h M) (p : Fin h × Fin (M+1)) := spin (x p.1 p.2)
  have hs (x y : RodColumn h M) :
      columnPair K x y = K / (↑(M+1 : ℕ) : ℝ) * ∑ p, v x p * v y p := by
    simp only [columnPair,traceProduct,Fintype.sum_prod_type,Finset.mul_sum,v,mul_assoc]
  simp only [openKernel,hs]
  exact posSemidef_weighted_exp_dotProduct v _ (by positivity)

theorem openKernel_pos (E : RodColumn h M → ℝ) (K : ℝ) (x y : RodColumn h M) :
    0 < openKernel E (columnPair K) x y := by
  rw [openKernel,Matrix.of_apply]
  positivity

theorem cylinderAction_eq_columnEnergy (K g X Y : ℝ)
    (z : CylinderVertex w h → SlabTrace M) :
    cylinderAction K g X Y z =
      (∑ i, columnEnergy K g Y (fun j => z (i,j))) +
        ∑ i, columnPair (axialCoupling K X i) (fun j => z (i,j))
          (fun j => z (finRotate w i,j)) := by
  rw [cylinderAction_split]
  simp only [columnEnergy,columnPair,Finset.sum_add_distrib]
  ring

theorem cylinderAction_open (K g Y : ℝ) (z : CylinderVertex (w+1) h → SlabTrace M) :
    cylinderAction K g 0 Y z =
      (∑ i, columnEnergy K g Y (fun j => z (i,j))) +
        ∑ i : Fin w, columnPair K (fun j => z (i.castSucc,j)) (fun j => z (i.succ,j)) := by
  rw [cylinderAction_eq_columnEnergy,add_right_inj,Fin.sum_univ_castSucc]
  have hs (i : Fin w) : finRotate (w+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  have he (i : Fin w) : axialCoupling K 0 i.castSucc = K :=
    ite_eq_right (by simp only [Fin.val_castSucc]; omega)
  have hz (x y : RodColumn h M) : columnPair 0 x y = 0 := by
    simp [columnPair,traceProduct]
  simp only [he,hs,show axialCoupling K 0 (Fin.last w) = 0 by simp [axialCoupling],hz,
    add_zero]

theorem stripAction_eq_openEnergy (d : Boundary) (hd : d = .periodic → 3 ≤ h)
    (K g a r : ℝ) (z : CylinderVertex (w+1) h → SlabTrace M) :
    stripAction d K g a r z = openEnergy (columnEnergy K g (seamStrength d K))
      (columnPair K) (columnField K a) (columnField K r) (Function.curry z) := by
  have hl (i : Fin (w+1)) : i.val = 0 ↔ i = 0 := by rw [Fin.ext_iff]; rfl
  have hr (i : Fin (w+1)) : i.val + 1 = w+1 ↔ i = Fin.last w := by
    simp only [Fin.ext_iff,Fin.val_last,Nat.add_right_cancel_iff]
  simp only [stripAction_eq d hd,cylinderAction_open,hl,hr,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Fintype.sum_ite_eq']
  rfl

theorem stripLogZ_eq_openPartition (d : Boundary) (hd : d = .periodic → 3 ≤ h)
    (K g : ℝ) (M w : ℕ) (a r : ℝ) :
    stripLogZ d K g M (w+1) h a r =
      Real.log (openPartition (columnEnergy (h := h) (M := M) K g (seamStrength d K))
        (columnPair K) (columnField K a) (columnField K r) w) -
        Real.log (Fintype.card (CylinderVertex (w+1) h → SlabTrace M) : ℝ) := by
  rw [stripLogZ,logMeanExp,openPartition]
  congr 2
  exact Fintype.sum_equiv (Equiv.curry (Fin (w+1)) (Fin h) (SlabTrace M)) _ _
    fun z => congrArg Real.exp (stripAction_eq_openEnergy d hd K g a r z)

theorem stripWall_eq_openPartition (d : Boundary) (hd : d = .periodic → 3 ≤ h)
    (K g : ℝ) (M w : ℕ) :
    stripWall d K g M (w+1) h =
      let E := columnEnergy (h := h) (M := M) K g (seamStrength d K)
      Real.log (openPartition E (columnPair K) (columnField K 1) (columnField K 1) w) -
      Real.log (openPartition E (columnPair K) (columnField K 1) (columnField K (-1)) w) := by
  rw [stripWall,stripLogZ_eq_openPartition d hd,stripLogZ_eq_openPartition d hd,
    sub_sub_sub_cancel_right]

end TFIMCKG
