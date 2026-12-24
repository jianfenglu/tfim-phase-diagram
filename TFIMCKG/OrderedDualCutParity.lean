module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity

/-! The two parity calculations for the literal rectangular
primal-reachability cut: each bounded dual face has even degree,
while the top and bottom boundary rows have odd cut counts. -/
@[expose] public section
namespace TFIMCKG
open scoped BigOperators

def orderedCutToggle (a b : Bool) : ℕ := if a=b then 0 else 1

theorem orderedCut_toggle_comp (a b c : Bool) :
    (orderedCutToggle a b+orderedCutToggle b c)%2=orderedCutToggle a c := by
  cases a <;> cases b <;> cases c <;> decide

theorem orderedCut_face_even (bl br tr tl : Bool) :
    Even (orderedCutToggle bl br+orderedCutToggle br tr+
      orderedCutToggle tr tl+orderedCutToggle tl bl) := by
  cases bl <;> cases br <;> cases tr <;> cases tl <;> decide

theorem orderedCut_row_mod (w : ℕ) (f : ℕ → Bool) :
    (∑ i∈Finset.range w, orderedCutToggle (f i) (f (i+1)))%2 =
      orderedCutToggle (f 0) (f w) := by
  induction w with
  | zero => cases h : f 0 <;> simp [orderedCutToggle,h]
  | succ w ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hb : orderedCutToggle (f w) (f (w+1))%2=orderedCutToggle (f w) (f (w+1)) := by
      apply Nat.mod_eq_of_lt
      cases f w <;> cases f (w+1) <;> decide
    rw [hb,orderedCut_toggle_comp]

theorem orderedCut_row_odd (w : ℕ) (f : ℕ → Bool) (h : f 0≠f w) :
    Odd (∑ i∈Finset.range w, orderedCutToggle (f i) (f (i+1))) := by
  rw [Nat.odd_iff]
  simpa only [orderedCutToggle,if_neg h] using orderedCut_row_mod w f

end TFIMCKG
