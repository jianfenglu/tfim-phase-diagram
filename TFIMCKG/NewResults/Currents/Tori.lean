module

public import TFIMCKG.NewResults.Currents.Grid
public import TFIMCKG.NewResults.Walls.Forward

/-!
# The two square grids

Appendix I.3.2, pp. 110–111, L4606–4617. The first grid has periods
`(L,0)` and `(0,L)`. In its diagonal double cover, crossing either
coordinate seam exchanges sheets. This gives periods `(L,L)` and
`(L,-L)`. Represent sheet `b` by the translate `(bL,0)`. Each seam test
records one coefficient of the period shift modulo two.
-/

@[expose] public section
namespace TFIMCKG.SpatialGrid

variable {L : ℕ}

/-- The positive step out of the last site crosses the coordinate seam. -/
def wrap (i : Fin L) : Bool := decide (i.val + 1 = L)

theorem wrap_eq_true_iff [NeZero L] (i : Fin L) : wrap i = true ↔ i = -1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [← Fin.neg_last n, neg_neg, Fin.ext_iff]
  simp [wrap]

@[simp] theorem wrap_neg_one [NeZero L] : wrap (-1 : Fin L) = true :=
  (wrap_eq_true_iff _).mpr rfl

private theorem constant_on_axis (f : Fin L → ZMod 2)
    (hs : ∀ i, wrap i = false → f (finRotate L i) = f i) (i j : Fin L) : f i = f j := by
  have := i.neZero
  have h (k : Fin L) : f k = f 0 := by
    obtain ⟨m, hm⟩ := k
    induction m with
    | zero => rfl
    | succ n ih =>
      have hn : n < L := by omega
      have hr : finRotate L ⟨n, hn⟩ = ⟨n + 1, hm⟩ :=
        Fin.ext ((finRotate_val_eq_mod _).trans (Nat.mod_eq_of_lt hm))
      have hw : wrap (⟨n, hn⟩ : Fin L) = false := decide_eq_false (Nat.ne_of_lt hm)
      rw [← hr, hs _ hw]
      exact ih hn
  exact (h i).trans (h j).symm

private theorem constant_on_square (f : CylinderVertex L L → ZMod 2)
    (hx : ∀ i j, wrap i = false → f (finRotate L i, j) = f (i, j))
    (hy : ∀ i j, wrap j = false → f (i, finRotate L j) = f (i, j)) :
    ∀ u v, f u = f v := by
  rintro ⟨i, j⟩ ⟨k, l⟩
  exact (constant_on_axis (fun x => f (x, j)) (fun x => hx x j) i k).trans
    (constant_on_axis (fun y => f (k, y)) (hy k) j l)

/-- The ordinary periodic square with positively oriented axial steps. -/
def square (L : ℕ) : SpatialGrid (CylinderVertex L L) where
  X := Equiv.prodCongr (finRotate L) (Equiv.refl _)
  Y := Equiv.prodCongr (Equiv.refl _) (finRotate L)
  commute _ := rfl
  connected f hx hy := by
    exact constant_on_square f (fun i j _ => hx (i,j)) (fun i j _ => hy (i,j))

@[simp] theorem square_X (i j : Fin L) : (square L).X (i,j) = (finRotate L i,j) := rfl
@[simp] theorem square_Y (i j : Fin L) : (square L).Y (i,j) = (i,finRotate L j) := rfl

/-- Horizontal period of the ordinary square. -/
def squareP : CylinderEdge L L → Bool
  | .inl (i, _) => wrap i
  | .inr _ => false

/-- Vertical period of the ordinary square. -/
def squareQ : CylinderEdge L L → Bool
  | .inl _ => false
  | .inr (_, j) => wrap j

/-- Lift a permutation by exchanging sheets at the marked origins. -/
def sheetStep {R : Type} (e : Equiv.Perm R) (p : R → Bool) : Equiv.Perm (R × Bool) where
  toFun r := (e r.1, r.2 ^^ p r.1)
  invFun r := (e.symm r.1, r.2 ^^ p (e.symm r.1))
  left_inv r := by simp
  right_inv r := by simp

/-- The diagonal cover of the ordinary square. Both wrap steps change sheet. -/
def diamond (L : ℕ) : SpatialGrid (CylinderVertex L L × Bool) where
  X := sheetStep (square L).X (fun r => wrap r.1)
  Y := sheetStep (square L).Y (fun r => wrap r.2)
  commute := by
    rintro ⟨⟨i,j⟩, b⟩
    exact congrArg (fun z => ((finRotate L i, finRotate L j), z))
      (Bool.xor_right_comm b (wrap j) (wrap i))
  connected := by
    intro f hx hy
    have h (b : Bool) : ∀ u v, f (u,b) = f (v,b) := by
      apply constant_on_square (fun r => f (r,b))
      · intro i j hi
        have he := hx ((i,j),b)
        change f ((finRotate L i,j), b ^^ wrap i) = f ((i,j),b) at he
        rwa [hi, Bool.xor_false] at he
      · intro i j hj
        have he := hy ((i,j),b)
        change f ((i,finRotate L j), b ^^ wrap j) = f ((i,j),b) at he
        rwa [hj, Bool.xor_false] at he
    rintro ⟨⟨i,j⟩, b⟩ ⟨v, c⟩
    by_cases hbc : b = c
    · subst c
      exact h b _ _
    have := i.neZero
    have he := hx ((-1,j),b)
    change f ((finRotate L (-1),j), b ^^ wrap (-1 : Fin L)) = f ((-1,j),b) at he
    have hb : (b ^^ true) = c := by cases b <;> cases c <;> first | rfl | contradiction
    rw [wrap_neg_one, hb] at he
    exact (h b _ _).trans (he.symm.trans (h c _ _))

@[simp] theorem diamond_X (i j : Fin L) (b : Bool) :
    (diamond L).X ((i,j),b) = ((finRotate L i,j), b ^^ wrap i) := rfl

@[simp] theorem diamond_Y (i j : Fin L) (b : Bool) :
    (diamond L).Y ((i,j),b) = ((i,finRotate L j), b ^^ wrap j) := rfl

/-- Coefficient of the period `(L,L)` modulo two. -/
def diamondP : ((CylinderVertex L L × Bool) ⊕ (CylinderVertex L L × Bool)) → Bool
  | .inl ((i,_),b) => wrap i && b
  | .inr ((_,j),b) => wrap j && b

/-- Coefficient of the period `(L,-L)` modulo two. -/
def diamondQ : ((CylinderVertex L L × Bool) ⊕ (CylinderVertex L L × Bool)) → Bool
  | .inl ((i,_),b) => wrap i && b
  | .inr ((_,j),b) => wrap j && !b

end TFIMCKG.SpatialGrid
