module

public import TFIMCKG.NewResults.Erasure.Prefix
public import TFIMCKG.NewResults.Schatten.Dual
public import TFIMCKG.NewResults.Schatten.Ideal

/-! The weighted partial trace in L5799, p. 157. Test with the
norming trace functional of the actual output. This avoids introducing
a norm of noneven order. -/

public section
namespace TFIMCKG
open scoped Matrix Kronecker Matrix.Norms.L2Operator

variable {p o : Type*} [Fintype p] [Fintype o] [DecidableEq p] [DecidableEq o]

private theorem prefixMean_trace (θ V : Matrix p p ℂ) (X : Matrix (p × o) (p × o) ℂ)
    (Z : Matrix o o ℂ) :
    (prefixMean θ (X * (V ⊗ₖ (1 : Matrix o o ℂ))) * Z).trace =
      (X * ((V * θ) ⊗ₖ Z)).trace := by
  rw [prefixMean, ← exteriorPartialTrace_trace_pair, mul_assoc, Matrix.trace_mul_comm,
    mul_assoc, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    mul_assoc, ← Matrix.mul_kronecker_mul, one_mul]

private theorem prefixMean_dual_tensor {m : ℕ} (hm : 0 < m) (R : Matrix p p ℂ)
    (hR : R.IsHermitian) (V : Matrix p p ℂ) (Y : Matrix o o ℂ) :
    ((V * R) ⊗ₖ (1 : Matrix o o ℂ)) *
        (((R ⊗ₖ Y)ᴴ * (R ⊗ₖ Y))^(m-1) * (R ⊗ₖ Y)ᴴ) =
      (V * R^(2*m)) ⊗ₖ ((Yᴴ * Y)^(m-1) * Yᴴ) := by
  rw [Matrix.conjTranspose_kronecker, hR.eq, ← Matrix.mul_kronecker_mul,
    matrix_kronecker_pow, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    one_mul, mul_assoc V, ← sq, ← pow_mul, ← pow_succ, ← pow_succ',
    show 2*(m-1)+1+1 = 2*m by omega]

private theorem prefixMean_cancel {m : ℕ} (hm : 0 < m) (Y : Matrix o o ℂ)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ‖(Y * ((Yᴴ * Y)^(m-1) * Yᴴ)).trace‖ ≤ D * schattenEven m Y ^ (2*m-1)) :
    schattenEven m Y ≤ D := by
  by_cases hp : 0 < schattenEven m Y
  · apply le_of_mul_le_mul_right _ (pow_pos hp (2*m-1))
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2*m), schattenEven_pow hm]
    refine le_trans (Complex.re_le_norm _) ?_
    rw [Matrix.trace_mul_comm Y, mul_assoc, ← pow_succ,
      Nat.sub_add_cancel hm] at h
    exact h
  · exact (le_of_not_gt hp).trans hd

/-- If R is the normalized short root, the only cost left is the
operator norm of the change of right weight. No restriction on X. -/
theorem schattenEven_prefixMean {m : ℕ} (hm : 0 < m) (R : Matrix p p ℂ)
    (hR : R.IsHermitian) (h1 : schattenEven m R = 1) (V : Matrix p p ℂ)
    (X : Matrix (p × o) (p × o) ℂ) :
    schattenEven m (prefixMean (R^(2*m)) (X * (V ⊗ₖ (1 : Matrix o o ℂ)))) ≤
      schattenEven m X * ‖V * R‖ := by
  let Y := prefixMean (R^(2*m)) (X * (V ⊗ₖ (1 : Matrix o o ℂ)))
  have hX : 0 ≤ schattenEven m X := Real.rpow_nonneg (schattenEven_moment_nonneg _ _) _
  have hV : ‖(V * R) ⊗ₖ (1 : Matrix o o ℂ)‖ ≤ ‖V * R‖ :=
    NonUnitalStarAlgHom.norm_apply_le (physicalIdleEmbedding (m := o)) (V * R)
  refine prefixMean_cancel hm Y (by positivity) ?_
  rw [prefixMean_trace, ← prefixMean_dual_tensor hm R hR, ← mul_assoc]
  refine (schattenEven_trace_dual hm _ _).trans ?_
  rw [schattenEven_kronecker, h1, one_mul]
  refine mul_le_mul_of_nonneg_right ((schattenEven_mul_right_le hm X _).trans
    (mul_le_mul_of_nonneg_left hV hX)) (pow_nonneg ?_ _)
  exact Real.rpow_nonneg (schattenEven_moment_nonneg _ _) _

variable {c : Type*} [Fintype c] [DecidableEq c]

/-- Use a second copy of C with normalized short root B. Its inverse
cancels before tracing, so only the true marginal of R^(2m) remains.
The retained register can include the original C and any exterior. -/
theorem schattenEven_prefixProjection_product {m : ℕ} (hm : 0 < m)
    (R : Matrix (c × p) (c × p) ℂ) (hR : R.IsHermitian) (h1 : schattenEven m R = 1)
    (B V : Matrix c c ℂ) (hB : schattenEven m B = 1) (hV : B*V = 1)
    (A W : Matrix p p ℂ) (hA : schattenEven m A = 1) (hW : A*W = 1)
    (D : Matrix o o ℂ) (X : Matrix (p × o) (p × o) ℂ) :
    schattenEven m (prefixProjection (R^(2*m)) X * (A ⊗ₖ D)) ≤
      schattenEven m (X * (A ⊗ₖ D)) * ‖(V ⊗ₖ W) * R‖ := by
  have h := schattenEven_prefixMean hm R hR h1 (V ⊗ₖ W)
    (exteriorRegisterReindex (Equiv.prodAssoc c p o).symm (B ⊗ₖ (X * (A ⊗ₖ D))))
  rw [prefixMean_product_cancel _ B V W hV, mul_assoc X, ← Matrix.mul_kronecker_mul,
    hW, mul_one, schattenEven_reindex, schattenEven_kronecker, hB, one_mul] at h
  rw [prefixProjection_product, schattenEven_kronecker, hA, one_mul]
  exact h

end TFIMCKG
