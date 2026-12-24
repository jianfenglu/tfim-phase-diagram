module

public import TFIMCKG.NewResults.Schatten.Even
public import TFIMCKG.ExteriorRegisterReindex

/-! Unnormalized even Schatten norms on a split register, Appendix L.2.3. -/

public section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

theorem schattenEven_reindex (e : n ≃ k) (X : Matrix n n ℂ) (m : ℕ) :
    schattenEven m (exteriorRegisterReindex e X) = schattenEven m X := by
  rw [schattenEven, show (exteriorRegisterReindex e X)ᴴ = exteriorRegisterReindex e Xᴴ
    from (map_star _ X).symm, ← map_mul, ← map_pow, exteriorRegisterReindex_trace]
  rfl

theorem matrix_kronecker_pow (X : Matrix n n ℂ) (Y : Matrix k k ℂ) (m : ℕ) :
    (X ⊗ₖ Y)^m = (X^m) ⊗ₖ (Y^m) := by
  induction m with
  | zero => simp only [pow_zero, Matrix.one_kronecker_one]
  | succ m ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, pow_succ, pow_succ]

theorem schattenEven_kronecker (m : ℕ) (X : Matrix n n ℂ) (Y : Matrix k k ℂ) :
    schattenEven m (X ⊗ₖ Y) = schattenEven m X * schattenEven m Y := by
  have h := ((Matrix.posSemidef_conjTranspose_mul_self X).pow m).trace_nonneg
  have hi := (Complex.nonneg_iff.mp h).2
  rw [schattenEven, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    matrix_kronecker_pow, Matrix.trace_kronecker, Complex.mul_re, ← hi, zero_mul, sub_zero,
    Real.mul_rpow (schattenEven_moment_nonneg m X) (schattenEven_moment_nonneg m Y)]
  rfl

end TFIMCKG
