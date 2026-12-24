module

public import TFIMCKG.NewResults.Local.Radial
public import TFIMCKG.NewResults.Lift.PeriodGrid
import TFIMCKG.NewResults.Slab.Arc

/-!
# Radial winding as a difference of face values

Appendix J.9.4, p. 141, L5404–5409. Sum a dual gradient along the
positive horizontal half-period path. The two endpoint terms survive,
including for a path crossing the coordinate seam.
-/

public section
namespace TFIMCKG.SpatialGrid
open scoped Fin.NatCast

variable {w n : ℕ} [NeZero w]

private theorem radialCut_jump (hw : 2 ≤ w) (z r : CylinderVertex w n) :
    radialCut z (.inr ((rectangle w n).X r)) ≠ radialCut z (.inr r) ↔
      r = z ∨ r = (cutColumn z,z.2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne w)
  obtain ⟨i,j⟩ := r
  by_cases hj : j = z.2
  · subst j
    have hr (x : Fin (m + 1)) :
        radialCut z (.inr (x,z.2)) = decide (x ∈ slabArc z.1 (cutColumn z)) := by
      apply decide_eq_decide.mpr
      rw [mem_slabArc, cutColumn, cutLevel]
      simp only [true_and, add_sub_cancel_left, Fin.val_natCast,
        Nat.mod_eq_of_lt (show (m + 1) / 2 < m + 1 by omega)]
      rfl
    rw [rectangle_X, finRotate_apply, hr, hr, ne_comm, slabArc_jump_iff (ne_cutColumn hw z)]
    simp only [Prod.ext_iff, and_true]
  · simp [rectangle_X, radialCut, hj, Prod.ext_iff]

private theorem radialCut_boundary (hw : 2 ≤ w) (z r : CylinderVertex w n) :
    binaryBit (radialCut z (.inr ((rectangle w n).X r))) + binaryBit (radialCut z (.inr r)) =
      (if r = z then 1 else 0) + (if r = (cutColumn z,z.2) then 1 else 0) := by
  have hj := radialCut_jump hw z r
  have hne : z ≠ (cutColumn z,z.2) := fun he => ne_cutColumn hw z (congrArg Prod.fst he)
  have one : ∀ a b : Bool, a ≠ b → binaryBit a + binaryBit b = 1 := by decide
  by_cases ha : r = z
  · rw [one _ _ (hj.mpr (Or.inl ha)), ite_eq_left ha,
      ite_eq_right (ha.trans_ne hne), add_zero]
  by_cases hb : r = (cutColumn z,z.2)
  · rw [one _ _ (hj.mpr (Or.inr hb)), ite_eq_right ha, ite_eq_left hb, zero_add]
  rw [not_ne_iff.mp (mt hj.mp (not_or.mpr ⟨ha,hb⟩)), ZModModule.add_self,
    ite_eq_right ha, ite_eq_right hb, zero_add]

/-- For a boundary, the cut counts the difference between its central
and outer face potentials in characteristic two. -/
theorem flux_radialCut (hw : 2 ≤ w) (z : CylinderVertex w n)
    {D : CylinderEdge w n → ZMod 2} {f : CylinderVertex w n → ZMod 2}
    (hf : D ∘ (rectangle w n).dualEdge = (rectangle w n).gradient f) :
    flux D (radialCut z) = f z + f (cutColumn z,z.2) := by
  have hc := (rectangle w n).cup_dual D (binaryBit ∘ radialCut z)
  rw [hf] at hc
  rw [← show _ = flux D (radialCut z) from hc]
  have hz (r : CylinderVertex w n) : radialCut z (.inl r) = false := rfl
  simp only [cup, Function.comp_apply, hz, binaryBit_false, mul_zero, add_zero, gradient,
    src, dst, Sum.elim_inl, id_eq, add_mul, Finset.sum_add_distrib]
  rw [Equiv.sum_comp (rectangle w n).X (fun r => f r * binaryBit (radialCut z (.inr r)))]
  simp only [← Finset.sum_add_distrib, ← mul_add, radialCut_boundary hw z]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']

end TFIMCKG.SpatialGrid
