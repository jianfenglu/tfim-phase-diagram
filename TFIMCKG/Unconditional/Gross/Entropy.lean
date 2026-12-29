module
public import TFIMCKG.Unconditional.Gross.Diagonal
public import TFIMCKG.EntropyTransport
public import TFIMCKG.EntropyTraceFrechet

/-! The entropy at the zero Hamiltonian in the eigenbasis of an arbitrary
normalized Hermitian trial matrix, including signed and singular trials. -/

public section
namespace TFIMCKG.Gross
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem square_log_trace {Y : Matrix n n ℂ} (hY : Y.IsHermitian) :
    (Y * Y * cfc Real.log (Y * Y)).trace.re =
    ∑ i, hY.eigenvalues i ^ 2 * Real.log (hY.eigenvalues i ^ 2) := by
  rw [← entropyTrace_cfc_squareLog_eq hY, hY.cfc_eq, Matrix.IsHermitian.cfc,
    trace_conjugate, Matrix.trace_diagonal, Complex.re_sum]
  rfl

variable [Nonempty n]

private theorem log_zero_gibbs :
    cfc Real.log (gibbsState (0 : Matrix n n ℂ) Matrix.isHermitian_zero) =
    -(Real.log (Fintype.card n) • (1 : Matrix n n ℂ)) := by
  have h := matrixLog_gibbsState (0 : Matrix n n ℂ) Matrix.isHermitian_zero
  simpa [matrixLog, partitionFunction, gibbsWeight] using h

theorem zero_gibbs_entropy {Y : Matrix n n ℂ} (hY : Y.IsHermitian)
    (hn : ‖gaussianVectorizeEquiv n Y‖ = 1) :
    squaredTransportEntropy Y (gibbsSqrt 0 Matrix.isHermitian_zero) =
    ∑ i, hY.eigenvalues i ^ 2 * (Real.log (hY.eigenvalues i^2) + Real.log (Fintype.card n)) := by
  have htr : (Y * Y).trace = 1 := by
    have h : gaussianHSNormSq Y = 1 := by rw [← gaussianVectorize_norm_sq, hn, one_pow]
    simpa only [hY.eq, h, Complex.ofReal_one] using trace_conjTranspose_mul_eq_gaussianHSNormSq Y
  unfold squaredTransportEntropy
  dsimp only
  rw [gibbsSqrt_mul_self, log_zero_gibbs, sub_neg_eq_add, mul_add, Matrix.mul_smul, mul_one,
    Matrix.trace_add, Complex.add_re, square_log_trace hY, Matrix.trace_smul, htr,
    Complex.real_smul, mul_one, Complex.ofReal_re]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, eigenvalue_mass hY hn, one_mul]

end TFIMCKG.Gross
