module

public import TFIMCKG.Gibbs
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Faithful finite matrix relative entropy and its exact normalized Gibbs decomposition. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix ComplexOrder

variable {n : Type*} [Fintype n]

/-- A finite faithful density matrix. Trace is the ordinary unnormalized matrix trace. -/
structure FaithfulDensityMatrix (n : Type*) [Fintype n] where
  matrix : Matrix n n ℂ
  posDef : matrix.PosDef
  trace_one : matrix.trace = 1

variable [DecidableEq n]

/-- The logarithm of a positive definite matrix, using the real spectral calculus. -/
def matrixLog (A : Matrix n n ℂ) (_hA : A.PosDef) : Matrix n n ℂ := cfc Real.log A

/-- On each energy eigenvector, the logarithm acts by the real log of the positive
eigenvalue. Mathlib's Hermitian spectral calculus handles degeneracies. -/
theorem matrixLog_eq_spectral (A : Matrix n n ℂ) (hA : A.PosDef) :
    matrixLog A hA = hA.isHermitian.cfc Real.log :=
  hA.isHermitian.cfc_eq Real.log

theorem matrixLog_isHermitian (A : Matrix n n ℂ) (hA : A.PosDef) :
    (matrixLog A hA).IsHermitian :=
  cfc_predicate Real.log A

omit [DecidableEq n] in
private theorem ofReal_trace_re_mul_hermitian {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (A * B).trace = (A * B).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]

/-- Umegaki relative entropy on faithful density matrices, with natural logarithms. -/
def umegakiEntropy (ρ σ : FaithfulDensityMatrix n) : ℝ :=
  (ρ.matrix * (matrixLog ρ.matrix ρ.posDef - matrixLog σ.matrix σ.posDef)).trace.re

/-- The real relative entropy equals the complex trace exactly, with no imaginary part. -/
theorem ofReal_umegakiEntropy (ρ σ : FaithfulDensityMatrix n) :
    (umegakiEntropy ρ σ : ℂ) =
    (ρ.matrix * (matrixLog ρ.matrix ρ.posDef - matrixLog σ.matrix σ.posDef)).trace :=
  ofReal_trace_re_mul_hermitian ρ.posDef.isHermitian
    ((matrixLog_isHermitian _ _).sub (matrixLog_isHermitian _ _))

@[simp] theorem umegakiEntropy_self (ρ : FaithfulDensityMatrix n) :
    umegakiEntropy ρ ρ = 0 := by simp [umegakiEntropy]

private theorem cfc_exp_eq_matrix_exp {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc Real.exp A = NormedSpace.exp A := by
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let u := Unitary.toUnits hA.eigenvectorUnitary
  have hdiag : A = (u : Matrix n n ℂ) * D * (↑u⁻¹ : Matrix n n ℂ) :=
    hA.spectral_theorem
  conv_rhs => rw [hdiag, Matrix.exp_units_conj u D]
  rw [hA.cfc_eq Real.exp, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  dsimp only [D]
  rw [Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  change (u : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ)) *
      (↑u⁻¹ : Matrix n n ℂ) = _
  simp only [Complex.ofReal_exp]

variable [Nonempty n]

/-- The normalized Gibbs state as a faithful density matrix. -/
def gibbsDensity (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) : FaithfulDensityMatrix n :=
  ⟨gibbsState Q hQ, gibbsState_posDef Q hQ, gibbsState_trace Q hQ⟩

/-- The normalized Gibbs matrix log contains the scalar log partition function. -/
theorem matrixLog_gibbsState (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    matrixLog (gibbsState Q hQ) (gibbsState_posDef Q hQ) =
      -Q - Real.log (partitionFunction Q) • (1 : Matrix n n ℂ) := by
  let Z := partitionFunction Q
  have hv : 0 < Z := partitionFunction_pos Q hQ
  have hf : Continuous (fun x : ℝ => Z⁻¹ * Real.exp x) := continuous_const.mul Real.continuous_exp
  have hgc : ContinuousOn Real.log ((fun x : ℝ => Z⁻¹ * Real.exp x) '' spectrum ℝ (-Q)) := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := hx
    exact (Real.continuousAt_log (mul_pos (inv_pos.mpr hv) (Real.exp_pos y)).ne').continuousWithinAt
  change cfc Real.log (Z⁻¹ • NormedSpace.exp (-Q)) = _
  rw [← cfc_exp_eq_matrix_exp hQ.neg,
    ← cfc_const_mul Z⁻¹ Real.exp (-Q),
    ← cfc_comp' _ _ _ hgc hf.continuousOn hQ.neg.isSelfAdjoint]
  simp_rw [Real.log_mul (inv_ne_zero hv.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
  change cfc (fun x : ℝ => -Real.log Z + id x) (-Q) = _
  rw [cfc_const_add _ id (-Q) (ha := hQ.neg.isSelfAdjoint), cfc_id ℝ (-Q)]
  rw [Algebra.algebraMap_eq_smul_one, neg_smul]
  abel

/-- For a traceless variation the scalar log partition term cancels exactly. -/
theorem trace_mul_matrixLog_gibbsState_of_trace_eq_zero (Q : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (X : Matrix n n ℂ) (hX : X.trace = 0) :
    (X * matrixLog (gibbsState Q hQ) (gibbsState_posDef Q hQ)).trace = -(X * Q).trace := by
  rw [matrixLog_gibbsState, mul_sub, mul_neg, Matrix.mul_smul, mul_one,
    Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul, hX, smul_zero, sub_zero]

/-- Entropy relative to the normalized Gibbs state equals negative von Neumann
entropy plus energy and the full log partition function. -/
theorem umegakiEntropy_gibbsDensity (ρ : FaithfulDensityMatrix n)
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    umegakiEntropy ρ (gibbsDensity Q hQ) =
      (ρ.matrix * matrixLog ρ.matrix ρ.posDef).trace.re +
      (ρ.matrix * Q).trace.re + Real.log (partitionFunction Q) := by
  change (ρ.matrix * (matrixLog ρ.matrix ρ.posDef -
    matrixLog (gibbsState Q hQ) (gibbsState_posDef Q hQ))).trace.re = _
  rw [matrixLog_gibbsState]
  simp only [mul_sub, mul_neg, Matrix.mul_smul, mul_one, Matrix.trace_sub, Matrix.trace_neg,
    Matrix.trace_smul, ρ.trace_one, Complex.real_smul, mul_one, Complex.sub_re, Complex.neg_re,
    Complex.ofReal_re]
  ring

end TFIMCKG
