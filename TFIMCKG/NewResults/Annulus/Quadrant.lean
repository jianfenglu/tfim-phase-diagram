module

public import TFIMCKG.NewResults.Annulus.Site
import Mathlib.Tactic.FinCases

/-!
# Rotated bonds and the radial cut

Appendix J.6.2, p. 130, L5184, and J.8.1, pp. 134–135, L5283.
A reflected coordinate reverses the orientation of a forward bond. In
that case label the bond by the image of its destination. Only the joint
from quadrant three to quadrant zero meets the positive radial cut.
-/

@[expose] public section
namespace TFIMCKG
open scoped Fin.NatCast

section Axis
variable {w s : ℕ} [NeZero w] (z : Fin w)

private theorem elbowPos_step (i : Fin s) (hi : (finRotate s i).val = i.val + 1) :
    finRotate w (elbowPos z i) = elbowPos z (finRotate s i) := by
  rw [finRotate_apply, elbowPos, elbowPos, hi, Nat.cast_succ (i.val + 1), add_assoc]

private theorem elbowNeg_step (i : Fin s) (hi : (finRotate s i).val = i.val + 1) :
    finRotate w (elbowNeg z (finRotate s i)) = elbowNeg z i := by
  rw [finRotate_apply, elbowNeg, elbowNeg, hi, Nat.cast_succ, ← sub_sub, sub_add_cancel]

private theorem elbowPos_ne (hw : 4*s+4 ≤ w) (i : Fin s) : elbowPos z i ≠ z := by
  intro he
  have h := elbowPos_val z hw i
  rw [he, sub_self, Fin.val_zero] at h
  omega

private theorem elbowNeg_ne (hw : 4*s+4 ≤ w) (i : Fin s)
    (hi : (finRotate s i).val = i.val + 1) : elbowNeg z (finRotate s i) ≠ z := by
  intro he
  have h := elbowNeg_val z hw (finRotate s i)
  rw [he, sub_self, Fin.val_zero, hi, ite_eq_right (by omega)] at h
  omega

private theorem elbowPos_zero [NeZero s] : elbowPos z (0 : Fin s) = finRotate w z := by
  rw [elbowPos, Fin.val_zero, Nat.zero_add, Nat.cast_one, finRotate_apply]

private theorem elbowNeg_zero [NeZero s] : elbowNeg z (0 : Fin s) = z := by
  rw [elbowNeg, Fin.val_zero, Nat.cast_zero, sub_zero]

end Axis

variable (a b : ℕ) {w n : ℕ} [NeZero w] [NeZero n] (z : CylinderVertex w n)

/-- The image of an internal spatial label. Only free, active labels
will be used for comparing endpoints. -/
def elbowBond (j : Fin 4) (e : CylinderEdge (a+b+a) (a+b+a)) : CylinderEdge w n :=
  match j.val, e with
  | 0, .inl v => .inl (elbowSite a b z j v)
  | 0, .inr v => .inr (elbowSite a b z j v)
  | 1, .inl v => .inr (elbowSite a b z j v)
  | 1, .inr v => .inl (elbowSite a b z j (cylinderDst (.inr v)))
  | 2, .inl v => .inl (elbowSite a b z j (cylinderDst (.inl v)))
  | 2, .inr v => .inr (elbowSite a b z j (cylinderDst (.inr v)))
  | _, .inl v => .inr (elbowSite a b z j (cylinderDst (.inl v)))
  | _, .inr v => .inl (elbowSite a b z j v)

/-- Both endpoints agree, up to the orientation of the forward label. -/
theorem elbowBond_endpoints (j : Fin 4) (e : CylinderEdge (a+b+a) (a+b+a))
    (he : plusSpatialCoupling a b 1 e ≠ 0) :
    (cylinderSrc (elbowBond a b z j e) = elbowSite a b z j (cylinderSrc e) ∧
      cylinderDst (elbowBond a b z j e) = elbowSite a b z j (cylinderDst e)) ∨
    (cylinderSrc (elbowBond a b z j e) = elbowSite a b z j (cylinderDst e) ∧
      cylinderDst (elbowBond a b z j e) = elbowSite a b z j (cylinderSrc e)) := by
  have hs := plusSpatialCoupling_step a b 1 e he
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · change (finRotate (a+b+a) x).val + y.val = x.val + y.val + 1 at hs
    have hx : (finRotate (a+b+a) x).val = x.val + 1 := by omega
    fin_cases j <;> simp [-finRotate_apply, elbowBond, elbowSite, cylinderSrc, cylinderDst, elbowPos_step _ x hx,
      elbowNeg_step _ x hx]
  · change x.val + (finRotate (a+b+a) y).val = x.val + y.val + 1 at hs
    have hy : (finRotate (a+b+a) y).val = y.val + 1 := by omega
    fin_cases j <;> simp [-finRotate_apply, elbowBond, elbowSite, cylinderSrc, cylinderDst, elbowPos_step _ y hy,
      elbowNeg_step _ y hy]

theorem radialCut_elbowBond (hn : 4*(a+b+a)+4 ≤ n) (j : Fin 4)
    (e : CylinderEdge (a+b+a) (a+b+a)) (he : plusSpatialCoupling a b 1 e ≠ 0) :
    radialCut z (elbowBond a b z j e) = false := by
  have hs := plusSpatialCoupling_step a b 1 e he
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · change (finRotate (a+b+a) x).val + y.val = x.val + y.val + 1 at hs
    have hx : (finRotate (a+b+a) x).val = x.val + 1 := by omega
    fin_cases j <;> simp [-finRotate_apply, elbowBond, elbowSite, cylinderDst, radialCut, elbowPos_ne z.2 hn,
      elbowNeg_ne z.2 hn x hx]
  · change x.val + (finRotate (a+b+a) y).val = x.val + y.val + 1 at hs
    have hy : (finRotate (a+b+a) y).val = y.val + 1 := by omega
    fin_cases j <;> simp [-finRotate_apply, elbowBond, elbowSite, cylinderDst, radialCut, elbowPos_ne z.2 hn,
      elbowNeg_ne z.2 hn y hy]

/-- Physical bonds at quadrant interfaces, indexed in port order. -/
def elbowJoin (j : Fin 4) (i : Fin b) : CylinderEdge w n :=
  match j.val with
  | 0 => .inl (z.1, elbowPos z.2 (plusIndex a b i))
  | 1 => .inr (elbowNeg z.1 (plusIndex a b i), z.2)
  | 2 => .inl (z.1, elbowNeg z.2 (plusIndex a b i))
  | _ => .inr (elbowPos z.1 (plusIndex a b i), z.2)

theorem elbowJoin_endpoints [NeZero (a+b+a)] (j : Fin 4) (i : Fin b) :
    (cylinderSrc (elbowJoin a b z j i) = elbowSite a b z j (0, plusIndex a b i) ∧
      cylinderDst (elbowJoin a b z j i) =
        elbowSite a b z (finRotate 4 j) (plusIndex a b i, 0)) ∨
    (cylinderSrc (elbowJoin a b z j i) =
        elbowSite a b z (finRotate 4 j) (plusIndex a b i, 0) ∧
      cylinderDst (elbowJoin a b z j i) = elbowSite a b z j (0, plusIndex a b i)) := by
  fin_cases j <;>
    simp [elbowJoin, elbowSite, cylinderSrc, cylinderDst, elbowPos_zero, elbowNeg_zero]

theorem radialCut_elbowJoin (hw : 4*(a+b+a)+4 ≤ w) (j : Fin 4) (i : Fin b) :
    radialCut z (elbowJoin a b z j i) = decide (j = 3) := by
  fin_cases j
  · rfl
  · change decide (_ ∧ _ ∧ _) = false
    apply decide_eq_false
    rw [elbowNeg_val z.1 hw]
    split <;> omega
  · rfl
  · change decide (_ ∧ _ ∧ _) = true
    apply decide_eq_true
    rw [elbowPos_val z.1 hw]
    exact ⟨rfl, by omega, by omega⟩

end TFIMCKG
