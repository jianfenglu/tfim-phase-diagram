module
public import TFIMCKG.SpinCutSupport
public import TFIMCKG.OrderedTrotterKernel
public import TFIMCKG.MagneticCenter

/-! Exact spectral weights for the physical terms at a spatial cut. -/

@[expose] public noncomputable section

namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem norm_of_isHermitian_sq_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hs : A * A = 1) : ‖A‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA.eq, hs, norm_one] at h
  nlinarith [norm_nonneg A]

theorem norm_pauliX_spectral (x : ι) : ‖pauliX x‖ = 1 :=
  norm_of_isHermitian_sq_one _ (pauliX_conjTranspose x) (by simpa [pow_two] using pauliX_sq x)

theorem norm_pauliZ_spectral (x : ι) : ‖pauliZ x‖ = 1 :=
  norm_of_isHermitian_sq_one _ (pauliZ_conjTranspose x) (pauliZ_mul_self x)

private theorem cutPauliY_eq (x : ι) : pauliY x = Complex.I • (pauliX x * pauliZ x) := by
  have hZ : pauliZ x = Matrix.diagonal (fun s : SpinConfig ι => (spin (s x) : ℂ)) := by
    ext r s
    by_cases h : r = s <;> simp [pauliZ, Matrix.diagonal, h]
  ext r s
  rw [Matrix.smul_apply, hZ, Matrix.mul_diagonal]
  by_cases h : r = flip x s <;> simp [pauliY, pauliX, h]

theorem norm_pauliY_spectral_le (x : ι) : ‖pauliY x‖ ≤ 1 := by
  rw [cutPauliY_eq, norm_smul, Complex.norm_I, one_mul]
  exact (Matrix.l2_opNorm_mul _ _).trans (by simp [norm_pauliX_spectral, norm_pauliZ_spectral])

theorem norm_pauliProposals_spectral_le (L : ℕ) (x : Site L) (a : Fin 3) :
    ‖pauliProposals L (x,a)‖ ≤ 1 := by
  fin_cases a
  · simp [norm_pauliX_spectral]
  · simpa using norm_pauliY_spectral_le x
  · simp [norm_pauliZ_spectral]

omit [DecidableEq ι] in
private theorem conjTranspose_spinCutBond (e : Finset ι) :
    (spinCutBond e)ᴴ = spinCutBond e := by
  ext r s
  by_cases h : r = s
  · subst s
    simp [spinCutBond, Matrix.diagonal]
  · simp [spinCutBond, Matrix.diagonal, h, Ne.symm h]

theorem isHermitian_spinInteriorHamiltonian (E : Finset (Finset ι)) (S : Finset ι) (K g : ℝ) :
    (spinInteriorHamiltonian E S K g).IsHermitian := by
  unfold Matrix.IsHermitian spinInteriorHamiltonian
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, cutBondTerm, cutFieldTerm,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_spinCutBond, pauliX_conjTranspose]

theorem norm_cutFieldTerm_spectral (g : ℝ) (x : ι) : ‖cutFieldTerm g x‖ = |g| := by
  rw [cutFieldTerm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    norm_pauliX_spectral, mul_one]

/-- The full product of longitudinal signs is a self-adjoint unitary,
whether used on an edge or on an arbitrary finite set. -/
theorem norm_spinCutBond_spectral (e : Finset ι) : ‖spinCutBond e‖ = 1 := by
  apply norm_of_isHermitian_sq_one _ (conjTranspose_spinCutBond e)
  rw [spinCutBond, Matrix.diagonal_mul_diagonal]
  ext r s
  by_cases h : r = s
  · subst s
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun x _ => by cases r x <;> norm_num [spin])
  · simp [Matrix.diagonal, h]

theorem norm_cutBondTerm_spectral (K : ℝ) (e : Finset ι) : ‖cutBondTerm K e‖ = |K| := by
  rw [cutBondTerm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    norm_spinCutBond_spectral, mul_one]

end TFIMCKG
