module

public import TFIMCKG.NewResults.Schatten.Tensor
public import TFIMCKG.ExteriorRegularization

/-! The prefix average of Appendix L.2.3, L5799. The first register
is discarded and the second is retained, including any spectator. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Kronecker

variable {c p o : Type*} [Fintype c] [Fintype p] [Fintype o]
  [DecidableEq c] [DecidableEq p] [DecidableEq o]

/-- Reduced matrix obtained by averaging on the first register. -/
def prefixMean (θ : Matrix p p ℂ) (X : Matrix (p × o) (p × o) ℂ) : Matrix o o ℂ :=
  exteriorPartialTrace ((θ ⊗ₖ (1 : Matrix o o ℂ)) * X)

/-- T_P uses the true marginal of the full state on C × P. -/
def prefixProjection (θ : Matrix (c × p) (c × p) ℂ) (X : Matrix (p × o) (p × o) ℂ) :
    Matrix (p × o) (p × o) ℂ :=
  (1 : Matrix p p ℂ) ⊗ₖ prefixMean (exteriorPartialTrace θ) X

omit [DecidableEq p] in
theorem prefixMean_apply (θ : Matrix p p ℂ) (X : Matrix (p × o) (p × o) ℂ) (a b : o) :
    prefixMean θ X a b = ∑ i, ∑ j, θ i j * X (j,a) (i,b) := by
  simp [prefixMean, exteriorPartialTrace_entries, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]

theorem prefixMean_right (θ : Matrix p p ℂ) (X : Matrix (p × o) (p × o) ℂ)
    (D : Matrix o o ℂ) :
    prefixMean θ (X * ((1 : Matrix p p ℂ) ⊗ₖ D)) = prefixMean θ X * D := by
  ext a b
  simp only [prefixMean_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem prefixMean_marginal (θ : Matrix (c × p) (c × p) ℂ)
    (X : Matrix (p × o) (p × o) ℂ) :
    prefixMean θ (exteriorRegisterReindex (Equiv.prodAssoc c p o).symm
      ((1 : Matrix c c ℂ) ⊗ₖ X)) = prefixMean (exteriorPartialTrace θ) X := by
  ext a b
  simp [prefixMean_apply, Fintype.sum_prod_type, Matrix.one_apply, Equiv.prodAssoc,
    exteriorPartialTrace_entries, ite_mul, mul_ite, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem prefixMean_product_cancel (θ : Matrix (c × p) (c × p) ℂ)
    (B V : Matrix c c ℂ) (W : Matrix p p ℂ) (h : B*V = 1)
    (X : Matrix (p × o) (p × o) ℂ) :
    prefixMean θ (exteriorRegisterReindex (Equiv.prodAssoc c p o).symm (B ⊗ₖ X) *
      ((V ⊗ₖ W) ⊗ₖ (1 : Matrix o o ℂ))) =
      prefixMean (exteriorPartialTrace θ) (X * (W ⊗ₖ (1 : Matrix o o ℂ))) := by
  let e := (Equiv.prodAssoc c p o).symm
  have he : (V ⊗ₖ W) ⊗ₖ (1 : Matrix o o ℂ) =
      exteriorRegisterReindex e (V ⊗ₖ (W ⊗ₖ (1 : Matrix o o ℂ))) := by
    ext ⟨⟨a,i⟩,x⟩ ⟨⟨b,j⟩,y⟩
    exact mul_assoc (V a b) (W i j) ((1 : Matrix o o ℂ) x y)
  rw [he, ← map_mul, ← Matrix.mul_kronecker_mul, h]
  exact prefixMean_marginal θ _

omit [DecidableEq c] in
theorem prefixProjection_product (θ : Matrix (c × p) (c × p) ℂ)
    (A : Matrix p p ℂ) (D : Matrix o o ℂ) (X : Matrix (p × o) (p × o) ℂ) :
    prefixProjection θ X * (A ⊗ₖ D) =
      A ⊗ₖ prefixMean (exteriorPartialTrace θ) (X * ((1 : Matrix p p ℂ) ⊗ₖ D)) := by
  rw [prefixProjection, ← Matrix.mul_kronecker_mul, one_mul, prefixMean_right]

end TFIMCKG
