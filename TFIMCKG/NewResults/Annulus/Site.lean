module

public import TFIMCKG.NewResults.Annulus.Layout
import Mathlib.Tactic.FinCases

/-!
# Four disjoint quadrants around a face

Appendix J.6.2, p. 130, L5184, and J.8.1, pp. 134–135, L5283.
The two half axes have cyclic offsets `i+1` and `-i`, in agreement
with the center of the common face. Embed the entire four squares,
including the isolated rods, and locate the active sites in the annulus.
-/

@[expose] public section
namespace TFIMCKG
open scoped Fin.NatCast

section Axis
variable {w s : ℕ} [NeZero w] (z : Fin w)

/-- An offset on the positive side of the face. -/
def elbowPos (i : Fin s) : Fin w := z + ((i.val + 1 : ℕ) : Fin w)

/-- An offset on the negative side, including the face coordinate. -/
def elbowNeg (i : Fin s) : Fin w := z - (i.val : Fin w)

variable (hw : 4*s+4 ≤ w)

include hw in
theorem elbowPos_val (i : Fin s) : (elbowPos z i - z).val = i.val + 1 := by
  rw [elbowPos, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]

include hw in
theorem elbowNeg_val (i : Fin s) :
    (elbowNeg z i - z).val = if i.val = 0 then 0 else w - i.val := by
  simp only [elbowNeg, sub_sub_cancel_left, Fin.val_neg, Fin.ext_iff, Fin.val_zero,
    Fin.val_natCast, Nat.mod_eq_of_lt (show i.val < w by omega)]

include hw in
private theorem elbowPos_eq (i j : Fin s) : elbowPos z i = elbowPos z j ↔ i = j := by
  refine ⟨fun h => Fin.ext ?_, fun h => h ▸ rfl⟩
  have he := congrArg (fun x => (x - z).val) h
  simp only [elbowPos_val z hw] at he
  omega

include hw in
private theorem elbowNeg_eq (i j : Fin s) : elbowNeg z i = elbowNeg z j ↔ i = j := by
  refine ⟨fun h => Fin.ext ?_, fun h => h ▸ rfl⟩
  have he := congrArg (fun x => (x - z).val) h
  simp only [elbowNeg_val z hw] at he
  split_ifs at he <;> omega

include hw in
private theorem elbowPos_ne_neg (i j : Fin s) : elbowPos z i ≠ elbowNeg z j := by
  intro h
  have he := congrArg (fun x => (x - z).val) h
  simp only [elbowPos_val z hw, elbowNeg_val z hw] at he
  split at he <;> omega

include hw in
private theorem elbowNeg_ne_pos (i j : Fin s) : elbowNeg z i ≠ elbowPos z j :=
  (elbowPos_ne_neg z hw j i).symm

include hw in
private theorem elbowPos_mem {r : ℕ} (i : Fin s) :
    ((elbowPos z i - z).val ≤ r ∨ w < (elbowPos z i - z).val + r) ↔ i.val < r := by
  rw [elbowPos_val z hw]
  omega

include hw in
private theorem elbowNeg_mem {r : ℕ} (hr : r ≤ s) (hr' : 1 ≤ r) (i : Fin s) :
    ((elbowNeg z i - z).val ≤ r ∨ w < (elbowNeg z i - z).val + r) ↔ i.val < r := by
  rw [elbowNeg_val z hw]
  split <;> omega

end Axis

variable (a b M : ℕ) {w n : ℕ} [NeZero w] [NeZero n] (z : CylinderVertex w n)

/-- Place the four squares by counterclockwise quarter turns. -/
def elbowSite (j : Fin 4) (v : CylinderVertex (a+b+a) (a+b+a)) : CylinderVertex w n :=
  match j.val with
  | 0 => (elbowPos z.1 v.1, elbowPos z.2 v.2)
  | 1 => (elbowNeg z.1 v.2, elbowPos z.2 v.1)
  | 2 => (elbowNeg z.1 v.1, elbowNeg z.2 v.2)
  | _ => (elbowPos z.1 v.2, elbowNeg z.2 v.1)

variable (hw : 4*(a+b+a)+4 ≤ w) (hn : 4*(a+b+a)+4 ≤ n)

include hw hn in
theorem elbowSite_eq {j k : Fin 4} {u v : CylinderVertex (a+b+a) (a+b+a)} :
    elbowSite a b z j u = elbowSite a b z k v ↔ j = k ∧ u = v := by
  refine ⟨fun h => ?_, by rintro ⟨rfl,rfl⟩; rfl⟩
  fin_cases j <;> fin_cases k <;>
    simp [elbowSite, elbowPos_eq z.1 hw, elbowNeg_eq z.1 hw, elbowPos_eq z.2 hn,
      elbowNeg_eq z.2 hn, elbowPos_ne_neg z.1 hw, elbowPos_ne_neg z.2 hn,
      elbowNeg_ne_pos z.1 hw, elbowNeg_ne_pos z.2 hn] at h
  all_goals first | exact ⟨rfl, Prod.ext h.1 h.2⟩ | exact ⟨rfl, Prod.ext h.2 h.1⟩

include hw hn in
private theorem elbowSite_mem_iff {r : ℕ} (hr : r ≤ a+b+a) (hr' : 1 ≤ r)
    (j : Fin 4) (v : CylinderVertex (a+b+a) (a+b+a)) :
    elbowSite a b z j v ∈ centeredBox z r ↔ v.1.val < r ∧ v.2.val < r := by
  fin_cases j <;>
    simp [centeredBox, elbowSite, elbowPos_mem z.1 hw, elbowNeg_mem z.1 hw hr hr',
      elbowPos_mem z.2 hn, elbowNeg_mem z.2 hn hr hr', and_comm]

/-- The entire plus avoids the inner square and lies within the outer square. -/
theorem elbowSite_mem (ha : 1 ≤ a) (hw : 4*(a+b+a)+4 ≤ w) (hn : 4*(a+b+a)+4 ≤ n)
    (j : Fin 4) (v : CylinderVertex (a+b+a) (a+b+a)) (hv : plusSite a b v) :
    elbowSite a b z j v ∈ centeredBox z (a+b+a) ∧ elbowSite a b z j v ∉ centeredBox z a := by
  rw [elbowSite_mem_iff a b z hw hn le_rfl (by omega),
    elbowSite_mem_iff a b z hw hn (show a ≤ a+b+a by omega) ha]
  unfold plusSite at hv
  omega

/-- Time levels are unchanged on every rod. -/
def elbowVertex :
    (Fin 4 × GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M) ↪
      GraphFKVertex (CylinderVertex w n) M where
  toFun v := (elbowSite a b z v.1 v.2.1, v.2.2)
  inj' := by
    rintro ⟨j,u,t⟩ ⟨k,v,s⟩ h
    simp only [Prod.mk.injEq, elbowSite_eq a b z hw hn] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    rfl

theorem elbowVertex_apply (j : Fin 4) (v : CylinderVertex (a+b+a) (a+b+a)) (t : Fin (M+1)) :
    elbowVertex a b M z hw hn (j,v,t) = (elbowSite a b z j v,t) := rfl

end TFIMCKG
