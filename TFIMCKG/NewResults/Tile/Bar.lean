module

public import TFIMCKG.NewResults.Tile.Ports
import Mathlib.Tactic.FinCases

/-!
# Coordinates of the four straight bars

Appendix J.6.2, p. 130, L5186 and J.8.1, pp. 134–135, L5283.
A row of the long cylinder has a copy number and a row within that
copy. Reverse the transverse coordinate in copies one and three so
that each top port matches the next bottom port, including the last
joint. The mesh time is unchanged.
-/

@[expose] public section
namespace TFIMCKG

variable {n b : ℕ}

/-- The transverse index, including the reversal in every other copy. -/
def barIndex (k : Fin 4) (i : Fin b) : Fin b := if k.val % 2 = 0 then i else i.rev

theorem barIndex_injective (k : Fin 4) : Function.Injective (barIndex (b := b) k) := by
  intro i j h
  unfold barIndex at h
  split at h
  · exact h
  · exact Fin.rev_injective h

theorem barIndex_next (k : Fin 4) (i : Fin b) :
    barIndex (finRotate 4 k) i = (barIndex k i).rev := by
  have ht : ∀ l : Fin 4, (finRotate 4 l).val % 2 = 0 ↔ l.val % 2 ≠ 0 := by decide
  simp only [barIndex, ht]
  by_cases hk : k.val % 2 = 0 <;> simp [hk]

/-- Label a reversed horizontal edge by the image of its destination.
This is a permutation of all labels, including the free wrap edge. -/
def barEdgeIndex (k : Fin 4) (i : Fin b) : Fin b :=
  if k.val % 2 = 0 then i else (finRotate b i).rev

theorem barEdgeIndex_injective (k : Fin 4) : Function.Injective (barEdgeIndex (b := b) k) := by
  intro i j h
  unfold barEdgeIndex at h
  split at h
  · exact h
  · exact (finRotate b).injective (Fin.rev_injective h)

theorem barEdgeIndex_lt (k : Fin 4) (i : Fin b) (hi : i.val + 1 < b) :
    (barEdgeIndex k i).val + 1 < b := by
  unfold barEdgeIndex
  split
  · exact hi
  · rw [Fin.val_rev, finRotate_val_eq_mod, Nat.mod_eq_of_lt hi]
    omega

theorem barEdgeIndex_endpoints (k : Fin 4) (i : Fin b) :
    (barEdgeIndex k i = barIndex k i ∧
      finRotate b (barEdgeIndex k i) = barIndex k (finRotate b i)) ∨
    (barEdgeIndex k i = barIndex k (finRotate b i) ∧
      finRotate b (barEdgeIndex k i) = barIndex k i) := by
  by_cases hk : k.val % 2 = 0
  · left
    simp only [barEdgeIndex, barIndex, ite_eq_left hk, and_self]
  right
  have := i.neZero
  simp only [barEdgeIndex, barIndex, ite_eq_right hk, true_and]
  rw [finRotate_apply, finRotate_apply, Fin.rev_add, sub_add_cancel]

/-- The shift into the central interval preserves every interior step. -/
theorem plusIndex_step (a : ℕ) (i : Fin b) (hi : i.val + 1 < b) :
    (plusIndex a b i).val + 1 < a+b+a ∧
      finRotate (a+b+a) (plusIndex a b i) = plusIndex a b (finRotate b i) := by
  have hl : a + i.val + 1 < a+b+a := by omega
  refine ⟨hl, Fin.ext ?_⟩
  rw [finRotate_val_eq_mod, plusIndex_val, plusIndex_val, finRotate_val_eq_mod,
    Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hi, add_assoc]

theorem barRow_exists (y : Fin (4*n)) :
    ∃ (k : Fin 4) (j : Fin n), finProdFinEquiv (k, j) = y :=
  ⟨_, _, finProdFinEquiv.apply_symm_apply y⟩

theorem barRow_next (k : Fin 4) (j : Fin n) (hj : j.val + 1 < n) :
    finRotate (4*n) (finProdFinEquiv (k, j)) = finProdFinEquiv (k, finRotate n j) := by
  have h : (finRotate n j).val = j.val + 1 :=
    (finRotate_val_eq_mod j).trans (Nat.mod_eq_of_lt hj)
  have hl : (finRotate n j).val + n * k.val < 4*n := (finProdFinEquiv (k, finRotate n j)).isLt
  apply Fin.ext
  rw [finRotate_val_eq_mod]
  change (j.val + n * k.val + 1) % (4*n) = (finRotate n j).val + n * k.val
  rw [Nat.add_right_comm, ← h, Nat.mod_eq_of_lt hl]

/-- A step at a joint carries to the next copy, cyclically. -/
theorem barRow_joint [NeZero n] (k : Fin 4) (j : Fin n) (hj : j.val + 1 = n) :
    finRotate (4*n) (finProdFinEquiv (k, j)) = finProdFinEquiv (finRotate 4 k, (0 : Fin n)) := by
  apply Fin.ext
  rw [finRotate_val_eq_mod]
  change (j.val + n * k.val + 1) % (4*n) = 0 + n * (finRotate 4 k).val
  rw [Nat.add_right_comm, hj, Nat.add_comm n (n * k.val), ← Nat.mul_succ,
    Nat.mul_comm 4 n, Nat.mul_mod_mul_left, Nat.zero_add, finRotate_val_eq_mod]

/-- The winding seam of the long cylinder is exactly joint three. -/
theorem barRow_last (k : Fin 4) (j : Fin n) :
    (finProdFinEquiv (k, j)).val + 1 = 4*n ↔ k = 3 ∧ j.val + 1 = n := by
  change j.val + n * k.val + 1 = 4*n ↔ _
  fin_cases k <;> norm_num
  · omega
  · omega
  · change ¬ j.val + n * 2 + 1 = 4*n
    omega
  · change j.val + n * 3 + 1 = 4*n ↔ j.val + 1 = n
    omega

variable (a b M : ℕ)

/-- The free-width cylinder visits the central bar of each of four copies. -/
def straightVertex :
    GraphFKVertex (CylinderVertex b (4*(a+b+a))) M ↪
      Fin 4 × GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M where
  toFun v :=
    let u := finProdFinEquiv.symm v.1.2
    (u.1, ((plusIndex a b (barIndex u.1 v.1.1), u.2), v.2))
  inj' := by
    rintro ⟨⟨i, y⟩, t⟩ ⟨⟨i', y'⟩, t'⟩ he
    obtain ⟨k, j, rfl⟩ := barRow_exists y
    obtain ⟨k', j', rfl⟩ := barRow_exists y'
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at he
    obtain ⟨rfl, ⟨⟨hi, rfl⟩, rfl⟩⟩ := he
    rw [barIndex_injective _ (plusIndex_injective a b hi)]

theorem straightVertex_apply (k : Fin 4) (i : Fin b) (j : Fin (a+b+a)) (t : Fin (M+1)) :
    straightVertex a b M ((i, finProdFinEquiv (k, j)), t) =
      (k, ((plusIndex a b (barIndex k i), j), t)) := by
  simp only [straightVertex, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]

end TFIMCKG
