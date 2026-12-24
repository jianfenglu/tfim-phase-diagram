module
public import TFIMCKG.OrderedTrotterSeam

/-! A marked intermediate spin configuration splits one transfer path
into the two actual imaginary-time matrix powers. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix
variable {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

theorem matrixPaths_marked_split (A : Matrix α α R) (f : α → R)
    (n : ℕ) (j : Fin n) (u v : α) :
    (∑ w : Fin n → α, matrixPathWeight A n u v w * f (w j)) =
      ∑ z : α, (A^(j.val+1)) u z * f z * (A^(n-j.val)) z v := by
  classical
  induction n generalizing u with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let e : α × (Fin n → α) ≃ (Fin (n+1) → α) := Fin.consEquiv (fun _ => α)
    have hpath (g : (Fin (n+1) → α) → R) :
        (∑ w : Fin (n+1) → α, matrixPathWeight A (n+1) u v w * g w) =
          ∑ a : α, ∑ w : Fin n → α, A u a * (matrixPathWeight A n a v w * g (Fin.cons (α := fun _ => α) a w)) := by
      calc
        _ = ∑ p : α × (Fin n → α),
              A u p.1 * (matrixPathWeight A n p.1 v p.2 * g (Fin.cons (α := fun _ => α) p.1 p.2)) := by
          refine (Fintype.sum_equiv e _ _ (fun p => ?_)).symm
          simp [e, Fin.consEquiv, matrixPathWeight, mul_assoc]
        _ = _ := Fintype.sum_prod_type _
    cases j using Fin.cases with
    | zero =>
      rw [hpath]
      simp only [Fin.cons_zero, Fin.val_zero, zero_add, pow_one, Nat.sub_zero]
      apply Finset.sum_congr rfl
      intro z _
      rw [matrix_pow_apply_eq_sum_paths, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
    | succ j =>
      rw [hpath]
      simp only [Fin.cons_succ, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      simp_rw [← Finset.mul_sum, ih j, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      have hz : (A ^ (j.val + 1 + 1)) u z = ∑ a : α, A u a * (A ^ (j.val+1)) a z := by
        rw [pow_succ', Matrix.mul_apply]
      rw [hz]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring

/-- Normal cyclic path with two diagonal observables. The first mark
is at slice zero, the second at the actual (not interpolated) mesh slice. -/
theorem matrixCyclic_marked_trace (A : Matrix α α R) (f g : α → R)
    (n : ℕ) (k : Fin (n+1)) :
    (A ^ k.val * Matrix.diagonal g * A ^ (n+1-k.val) * Matrix.diagonal f).trace =
      ∑ w : Fin (n+1) → α, f (w 0) * g (w k) *
        ∏ i : Fin (n+1), A (w i) (w (i+1)) := by
  classical
  let e : α × (Fin n → α) ≃ (Fin (n+1) → α) := Fin.consEquiv (fun _ => α)
  have hpath :
      (∑ w : Fin (n+1) → α, f (w 0) * g (w k) *
        ∏ i : Fin (n+1), A (w i) (w (i+1))) =
        ∑ u : α, f u * ∑ w : Fin n → α, matrixPathWeight A n u u w * g (Fin.cons (α := fun _ => α) u w k) := by
    calc
      _ = ∑ p : α × (Fin n → α), f p.1 *
          (matrixPathWeight A n p.1 p.1 p.2 * g (Fin.cons (α := fun _ => α) p.1 p.2 k)) := by
        refine (Fintype.sum_equiv e _ _ (fun p => ?_)).symm
        change f p.1 * (matrixPathWeight A n p.1 p.1 p.2 * g (Fin.cons (α := fun _ => α) p.1 p.2 k)) =
          f ((Fin.cons (α := fun _ => α) p.1 p.2) 0) * g ((Fin.cons (α := fun _ => α) p.1 p.2) k) *
          ∏ i : Fin (n+1), A ((Fin.cons (α := fun _ => α) p.1 p.2) i) ((Fin.cons (α := fun _ => α) p.1 p.2) (i+1))
        rw [matrixPathWeight_eq_cyclicProduct, Fin.cons_zero]
        ring
      _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [Finset.mul_sum]
  rw [hpath]
  cases k using Fin.cases with
  | zero =>
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Fin.cons_zero, ← Finset.sum_mul,
      ← matrix_pow_apply_eq_sum_paths]
    exact Finset.sum_congr rfl fun u _ => by ring
  | succ j =>
    simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub, Fin.cons_succ, matrixPaths_marked_split,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    simp only [Matrix.mul_diagonal]
    exact Finset.sum_congr rfl fun z _ => by ring

end TFIMCKG
