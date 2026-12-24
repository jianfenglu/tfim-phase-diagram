module

public import TFIMCKG.NewResults.Tile.Plus

/-!
# Bottom, left and reflected top ports of the free tile

Appendix J.6.1, p. 129, L5167–5172 and J.8.1, pp. 134–135,
L5283. Every port records both a central index and a time level.
Reflection preserves time and reverses the central index on the top.
-/

@[expose] public section
namespace TFIMCKG

variable (a b M : ℕ)

/-- Shift the width-`b` port interval past the initial arm. -/
def plusIndex (i : Fin b) : Fin (a+b+a) := Fin.castAdd a (Fin.natAdd a i)

theorem plusIndex_val (i : Fin b) : (plusIndex a b i).val = a + i.val := rfl

theorem plusIndex_injective : Function.Injective (plusIndex a b) := by
  intro i j h
  have he := congrArg Fin.val h
  rw [plusIndex_val, plusIndex_val] at he
  exact Fin.ext (Nat.add_left_cancel he)

theorem plusIndex_rev (i : Fin b) : (plusIndex a b i).rev = plusIndex a b i.rev := by
  rw [Fin.ext_iff, Fin.val_rev, plusIndex_val, plusIndex_val, Fin.val_rev]
  omega

variable [NeZero (a+b+a)]

/-- The bottom port indexed from left to right. -/
def plusBottom (p : Fin b × Fin (M+1)) : GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M :=
  ((plusIndex a b p.1, 0), p.2)

/-- The left port indexed from bottom to top. -/
def plusLeft (p : Fin b × Fin (M+1)) : GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M :=
  ((0, plusIndex a b p.1), p.2)

/-- The top port indexed from right to left. -/
def plusTop (p : Fin b × Fin (M+1)) : GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M :=
  (((plusIndex a b p.1).rev, (0 : Fin (a+b+a)).rev), p.2)

theorem plusReflect_left (p : Fin b × Fin (M+1)) :
    plusReflect a b M (plusLeft a b M p) = plusTop a b M p := rfl

theorem not_plusFar_bottom (p : Fin b × Fin (M+1)) :
    ¬ plusFar a b M (plusBottom a b M p) := by
  simp only [plusFar, plusBottom, plusIndex_val, Fin.val_zero]
  omega

theorem not_plusFar_left (p : Fin b × Fin (M+1)) :
    ¬ plusFar a b M (plusLeft a b M p) := by
  simp only [plusFar, plusLeft, plusIndex_val, Fin.val_zero]
  omega

theorem plusSite_bottom (p : Fin b × Fin (M+1)) : plusSite a b (plusBottom a b M p).1 := by
  left
  change a ≤ a + p.1.val ∧ a + p.1.val < a + b
  omega

theorem plusSite_left (p : Fin b × Fin (M+1)) : plusSite a b (plusLeft a b M p).1 := by
  right
  change a ≤ a + p.1.val ∧ a + p.1.val < a + b
  omega

theorem plusSite_top (p : Fin b × Fin (M+1)) : plusSite a b (plusTop a b M p).1 :=
  (plusSite_reflect a b _).mpr (plusSite_left a b M p)

theorem plusBottom_injective : Function.Injective (plusBottom a b M) := by
  intro p q h
  have ht := congrArg Prod.snd h
  exact Prod.ext (plusIndex_injective a b (congrArg (fun v => v.1.1) h)) ht

theorem plusLeft_injective : Function.Injective (plusLeft a b M) := by
  intro p q h
  have ht := congrArg Prod.snd h
  exact Prod.ext (plusIndex_injective a b (congrArg (fun v => v.1.2) h)) ht

theorem plusTop_injective : Function.Injective (plusTop a b M) :=
  (plusReflect a b M).injective.comp (plusLeft_injective a b M)

end TFIMCKG
