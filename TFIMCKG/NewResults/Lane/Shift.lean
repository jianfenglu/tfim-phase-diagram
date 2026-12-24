module

public import TFIMCKG.NewResults.Lane.Pairs

/-!
# Moving the seam of a rectangular chart

Appendix J.8.3, L5314–5318. Move the origin by k sites in the
longitudinal direction. The two local corrections to the global
seam differ by a constant on each side of the new cut, and these
two constants are opposite.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open scoped Fin.NatCast Classical

variable {L : ℕ} [NeZero L] (o : CylinderVertex L L) (i : Bool) (k : ℕ)

def shift : CylinderVertex L L :=
  if i then (o.1,o.2+(k : Fin L)) else (o.1+(k : Fin L),o.2)

/-- A local correction for an axis whose zero lies at o. -/
def correction (v : CylinderVertex L L) :=
  if i then decide (v.2.val < o.2.val) else decide (v.1.val < o.1.val)

theorem other_axis (v : CylinderVertex L L) :
    axis (shift o i k) (!i) v = axis o (!i) v := by
  cases i <;> rfl

omit [NeZero L] in
private theorem offset (v u : Fin L) : (v-u).val + u.val =
    v.val + if v.val < u.val then L else 0 := by
  have h := Fin.intCast_val_sub_eq_sub_add_ite v u
  split_ifs at * <;> omega

private theorem offset_shift (hk : k < L) (v u : Fin L) :
    (v-(u+(k : Fin L))).val = if (v-u).val < k then L+(v-u).val-k else (v-u).val-k := by
  rw [← sub_sub]
  have h := offset (v-u) (k : Fin L)
  rw [Fin.val_natCast,Nat.mod_eq_of_lt hk] at h
  split_ifs at * <;> omega

theorem axis_shift (hk : k < L) (v : CylinderVertex L L) :
    axis (shift o i k) i v =
      if axis o i v < k then L+axis o i v-k else axis o i v-k := by
  cases i
  · exact offset_shift k hk v.1 o.1
  exact offset_shift k hk v.2 o.2

private theorem correction_step (hk : k < L) (v u : Fin L) :
    (decide (v.val < u.val) ^^ decide (v.val < (u + (k : Fin L)).val)) =
      (decide ((v-u).val < k) ^^ decide (L ≤ u.val + k)) := by
  have h := offset v u
  rw [Fin.val_add_eq_ite,Fin.val_natCast,Nat.mod_eq_of_lt hk]
  by_cases hv : v.val < u.val <;> by_cases hs : (v-u).val < k <;>
    by_cases hu : L ≤ u.val + k <;> simp [hv,hs,hu] at h ⊢ <;> omega

theorem correction_shift (hk : k < L) :
    ∃ b : Bool, ∀ v, (correction o i v ^^ correction (shift o i k) i v) =
      (decide (axis o i v < k) ^^ b) := by
  cases i
  · exact ⟨_,fun v => correction_step k hk v.1 o.1⟩
  exact ⟨_,fun v => correction_step k hk v.2 o.2⟩

end TFIMCKG.Lane
