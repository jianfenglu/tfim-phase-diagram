module
public import TFIMCKG.DisorderedWorldlineReadout
/-! Same-mesh seam separation for an arbitrary Trotter transfer at
each slice. This is not an exponential of a per-slice sum: the
observation factor may itself be a product of diagonal and flip
transfers, with the original Lie ordering. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped Classical BigOperators Matrix Kronecker Matrix.Norms.Operator

variable {A B C : Type*}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

private theorem disorderedSeam_product_tensor {I : Type*} (l : List I)
    (X : I→Matrix B B ℂ) (Y : I→Matrix C C ℂ) :
    (l.map (fun j=>X j⊗ₖY j)).prod=(l.map X).prod⊗ₖ(l.map Y).prod := by
  induction l with
  | nil => simp
  | cons j l ih => simp only [List.map_cons,List.prod_cons,ih,←Matrix.mul_kronecker_mul]

theorem disorderedSeamTransfer_marked_split (DX : A→Matrix B B ℂ) (DY : A→Matrix C C ℂ)
    (O : Matrix B B ℂ) (M : ℕ) (w : Fin (M+1)→A) :
    disorderedMeshExteriorMarked (fun a=>DX a⊗ₖDY a) (O⊗ₖ(1 : Matrix C C ℂ)) w =
      (O*((List.finRange (M+1)).map (fun j=>DX (w j))).prod).trace *
        (((List.finRange (M+1)).map (fun j=>DY (w j))).prod).trace := by
  rw [disorderedExteriorMarked_eq_product,disorderedSeam_product_tensor,
    ←Matrix.mul_kronecker_mul,one_mul,Matrix.trace_kronecker]

omit [Fintype A] [DecidableEq A] in
theorem disorderedSeamTransfer_unmarked_split (DX : A→Matrix B B ℂ) (DY : A→Matrix C C ℂ)
    (M : ℕ) (w : Fin (M+1)→A) :
    disorderedMeshExteriorWeight (fun a=>DX a⊗ₖDY a) w =
      (((List.finRange (M+1)).map (fun j=>DX (w j))).prod).trace *
        (((List.finRange (M+1)).map (fun j=>DY (w j))).prod).trace := by
  unfold disorderedMeshExteriorWeight
  rw [←disorderedOrderedProduct_trace,disorderedSeam_product_tensor,Matrix.trace_kronecker]

theorem disorderedSeamTransfer_marked_ratio (DX : A→Matrix B B ℂ) (DY : A→Matrix C C ℂ)
    (O : Matrix B B ℂ) (M : ℕ) (w : Fin (M+1)→A)
    (hZ : (((List.finRange (M+1)).map (fun j=>DX (w j))).prod).trace≠0) :
    disorderedMeshExteriorMarked (fun a=>DX a⊗ₖDY a) (O⊗ₖ(1 : Matrix C C ℂ)) w =
      disorderedMeshExteriorWeight (fun a=>DX a⊗ₖDY a) w *
        ((O*((List.finRange (M+1)).map (fun j=>DX (w j))).prod).trace /
          (((List.finRange (M+1)).map (fun j=>DX (w j))).prod).trace) := by
  rw [disorderedSeamTransfer_marked_split,disorderedSeamTransfer_unmarked_split]
  field_simp

end TFIMCKG
