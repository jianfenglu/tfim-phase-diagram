module
public import TFIMCKG.DisorderedWorldlineMarked
public import TFIMCKG.DisorderedTraceOrderedPath
/-! The marked open exterior seam read in the literal order of the
time slices. This bridge retains the true noncommutative matrix mark. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical Matrix

variable {A B : Type*} [Fintype B] [DecidableEq B]

omit [Fintype B] [DecidableEq B] in
theorem disorderedExteriorOpen_eq_ordered (D : A→Matrix B B ℂ) (n : ℕ)
    (w : Fin (n+1)→A) (x y : B) (z : Fin n→B) :
    disorderedExteriorOpenWeight D n (w 0) (Fin.tail w) x y z =
      disorderedOrderedPathFactor n (fun j=>D (w j)) x y z := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [disorderedExteriorOpenWeight,disorderedOrderedPathFactor]
    exact congrArg (D (w 0) x (z 0) * ·) (ih (Fin.tail w) (z 0) (Fin.tail z))

theorem disorderedExteriorMarked_eq_product (D : A→Matrix B B ℂ) (O : Matrix B B ℂ)
    {M : ℕ} (w : Fin (M+1)→A) :
    disorderedMeshExteriorMarked D O w =
      (O*((List.finRange (M+1)).map (fun j=>D (w j))).prod).trace := by
  unfold disorderedMeshExteriorMarked Matrix.trace Matrix.diag
  simp_rw [Matrix.mul_apply,disorderedOrderedProduct_apply,Finset.mul_sum,
    disorderedExteriorOpen_eq_ordered]
  apply Finset.sum_congr rfl
  intro x _
  let F (p : B × (Fin M→B)) :=
    O x p.1 * disorderedOrderedPathFactor M (fun j=>D (w j)) p.1 x p.2
  change (∑ z : Fin (M+1)→B,F (z 0,Fin.tail z))=∑ v : B,∑ z : Fin M→B,F (v,z)
  rw [←Fintype.sum_prod_type F]
  exact Fintype.sum_equiv (Fin.consEquiv (fun _=>B)).symm _ _ (fun _=>rfl)

end TFIMCKG
