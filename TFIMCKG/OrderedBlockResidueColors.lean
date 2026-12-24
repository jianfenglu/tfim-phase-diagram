module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Set.Lattice

/-! Physical residue coloring of the block sites: two distinct
same-color centers are at least a color period apart in one
coordinate, so the entire comparison boxes with their collars
are disjoint. -/
@[expose] public section
namespace TFIMCKG

def orderedBlockClosedBox (R : ℕ) (x : ℕ×ℕ) : Set (ℕ×ℕ) :=
  {y | x.1≤y.1+R ∧ y.1≤x.1+R ∧ x.2≤y.2+R ∧ y.2≤x.2+R}

def orderedBlockResidueColor (d : ℕ) (hd : 0<d) (x : ℕ×ℕ) : Fin d×Fin d :=
  (⟨x.1%d,Nat.mod_lt _ hd⟩,⟨x.2%d,Nat.mod_lt _ hd⟩)

private theorem ordered_residue_separated {d a b : ℕ}
    (h : a%d=b%d) (hne : a≠b) : a+d≤b ∨ b+d≤a := by
  have ha := Nat.mod_add_div a d
  have hb := Nat.mod_add_div b d
  by_cases hq : a/d≤b/d
  · have hlt : a/d<b/d := by
      by_contra h'
      have hEq : a/d=b/d := by omega
      rw [hEq,h] at ha
      exact hne (ha.symm.trans hb)
    have hm := Nat.mul_le_mul_left d (show a/d+1≤b/d by omega)
    rw [Nat.mul_add,Nat.mul_one] at hm
    exact Or.inl (by omega)
  · have hm := Nat.mul_le_mul_left d (show b/d+1≤a/d by omega)
    rw [Nat.mul_add,Nat.mul_one] at hm
    exact Or.inr (by omega)

theorem ordered_sameColor_boxes_disjoint (R d : ℕ) (hd : 2*R<d)
    {x y : ℕ×ℕ} (hne : x≠y)
    (hColor : orderedBlockResidueColor d (by omega) x=orderedBlockResidueColor d (by omega) y) :
    Disjoint (orderedBlockClosedBox R x) (orderedBlockClosedBox R y) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  change x.1≤z.1+R ∧ z.1≤x.1+R ∧ x.2≤z.2+R ∧ z.2≤x.2+R at hx
  change y.1≤z.1+R ∧ z.1≤y.1+R ∧ y.2≤z.2+R ∧ z.2≤y.2+R at hy
  have h₁ : x.1%d=y.1%d := congrArg (fun t : Fin d×Fin d => t.1.val) hColor
  have h₂ : x.2%d=y.2%d := congrArg (fun t : Fin d×Fin d => t.2.val) hColor
  by_cases hh : x.1=y.1
  · have hn : x.2≠y.2 := fun h => hne (Prod.ext hh h)
    rcases ordered_residue_separated h₂ hn with h|h <;> omega
  · rcases ordered_residue_separated h₁ hh with h|h <;> omega

end TFIMCKG
