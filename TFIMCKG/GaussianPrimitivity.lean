module

public import TFIMCKG.GaussianCarre
public import TFIMCKG.GaussianCommutatorEnergy
public import TFIMCKG.GaussianTrace
public import TFIMCKG.GaussianDetailedBalance

/-! The scalar observable kernel for the exact Gaussian CKG generator. Its
proof uses the Gibbs expectation of the observable carré du champ rather
than an identification of the full doubled parent form with a slice. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The complex trace expression for the squared unnormalized Hilbert–Schmidt norm. -/
theorem trace_conjTranspose_mul_eq_gaussianHSNormSq (C : Matrix n n ℂ) :
    (Cᴴ * C).trace = (gaussianHSNormSq C : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    gaussianHSNormSq, Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  rw [Finset.sum_comm]
  rfl

private theorem trace_square_mul_gibbs {Q : Matrix n n ℂ} [Nonempty n]
    (hQ : Q.IsHermitian) (C : Matrix n n ℂ) :
    ((Cᴴ * C) * gibbsState Q hQ).trace = (gaussianHSNormSq (C * gibbsSqrt Q hQ) : ℂ) := by
  let R := gibbsSqrt Q hQ
  have hR : Rᴴ = R := (gibbsSqrt_posDef Q hQ).isHermitian.eq
  rw [← trace_conjTranspose_mul_eq_gaussianHSNormSq, Matrix.conjTranspose_mul,
    ← gibbsSqrt_mul_self Q hQ]
  change ((Cᴴ * C) * (R * R)).trace = ((Rᴴ * Cᴴ) * (C * R)).trace
  rw [hR]
  simpa only [mul_assoc] using Matrix.trace_mul_cycle (Cᴴ * C) R R

/-- The exact observable generator respects conjugate transposition. -/
theorem gaussianHeisenberg_conjTranspose {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    (gaussianHeisenberg hQ p A)ᴴ = gaussianHeisenberg hQ p Aᴴ := by
  unfold gaussianHeisenberg
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (gaussianCoherent_isHermitian hQ p).eq,
    Matrix.conjTranspose_sum]
  congr 1
  · rw [← neg_sub, smul_neg, Complex.star_def, Complex.conj_I, neg_smul, neg_neg]
  · apply Finset.sum_congr rfl
    intro a _
    rw [conjTranspose_integral_matrix]
    congr 1
    ext z : 1
    simp [heisenbergJumpDissipator, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.mul_assoc, add_comm]

/-- Tracing the exact carré du champ against the Gibbs state gives the weighted
commutator form with the Gibbs square root as right multiplier. -/
theorem trace_gaussianHeisenberg_carre_gibbs {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ} [Nonempty n]
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    ((gaussianHeisenberg hQ p (Aᴴ * A) - gaussianHeisenberg hQ p Aᴴ * A -
      Aᴴ * gaussianHeisenberg hQ p A) * gibbsState Q hQ).trace =
      (gaussianCommutatorEnergy Q p A (gibbsSqrt Q hQ) : ℂ) := by
  rw [gaussianHeisenberg_carre hQ p A, Matrix.sum_mul, Matrix.trace_sum, gaussianCommutatorEnergy,
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  let σ := gibbsState Q hQ
  let R := gibbsSqrt Q hQ
  let T (J : Matrix n n ℂ) := (J * A - A * J)ᴴ * (J * A - A * J)
  let F (z : ℝ) := gaussianWeight z • T (gaussianJump Q (p a) z)
  let f : Matrix n n ℂ →L[ℂ] ℂ :=
    ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulRight ℂ σ)).toContinuousLinearMap
  have hi := integrable_weighted_gaussianJump hQ (p a) T (by dsimp [T]; fun_prop)
  change f (∫ z : ℝ, F z) = Complex.ofReal (∫ z : ℝ, gaussianCommutatorDensity Q (p a) A R z)
  calc
    _ = ∫ z : ℝ, f (F z) := (f.integral_comp_comm hi).symm
    _ = ∫ z : ℝ, (gaussianCommutatorDensity Q (p a) A R z : ℂ) := by
      apply integral_congr_ae
      filter_upwards with z
      change ((F z) * σ).trace = _
      simp only [F, T, Matrix.smul_mul, Matrix.trace_smul, σ, trace_square_mul_gibbs hQ,
        gaussianCommutatorDensity, R, Complex.ofReal_mul, Complex.real_smul]
    _ = _ := integral_complex_ofReal

/-- Conditional implication isolating the only state-side input, Gibbs stationarity. -/
theorem gaussianCommutatorEnergy_eq_zero_of_stationary_kernel
    {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ} [Nonempty n]
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (A : Matrix n n ℂ)
    (hσ : gaussianGenerator hQ p (gibbsState Q hQ) = 0)
    (hA : gaussianHeisenberg hQ p A = 0) :
    gaussianCommutatorEnergy Q p A (gibbsSqrt Q hQ) = 0 := by
  have hAdj : gaussianHeisenberg hQ p Aᴴ = 0 := by
    rw [← gaussianHeisenberg_conjTranspose hQ p A, hA, Matrix.conjTranspose_zero]
  have hStat : (gaussianHeisenberg hQ p (Aᴴ * A) * gibbsState Q hQ).trace = 0 := by
    rw [← trace_mul_gaussianGenerator hQ, hσ, mul_zero, Matrix.trace_zero]
  have hE := trace_gaussianHeisenberg_carre_gibbs hQ p A
  rw [hA, hAdj, zero_mul, mul_zero, sub_zero, sub_zero, hStat] at hE
  exact Complex.ofReal_injective hE.symm

/-- All scalar observables are in the exact Gaussian CKG kernel. -/
@[simp] theorem gaussianHeisenberg_smul_one {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ) (c : ℂ) :
    gaussianHeisenberg hQ p (c • 1) = 0 := by
  simp [gaussianHeisenberg, heisenbergJumpDissipator, ← two_smul ℂ, smul_smul]

/-- Each of the three concrete Pauli proposals is Hermitian. -/
theorem pauliProposals_isHermitian (L : ℕ) (a : Site L × Fin 3) :
    (pauliProposals L a).IsHermitian := by
  obtain ⟨x, j⟩ := a
  fin_cases j
  · exact pauliX_conjTranspose x
  · exact pauliY_conjTranspose x
  · exact pauliZ_conjTranspose x

/-- The common zero mode of the exact Gaussian CKG observable generator
for the Pauli proposals is precisely the scalar identity line. -/
theorem gaussianPauliHeisenberg_eq_zero_iff (L : ℕ)
    {Q : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ} (hQ : Q.IsHermitian)
    (A : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
    gaussianHeisenberg hQ (pauliProposals L) A = 0 ↔ ∃ c : ℂ, A = c • 1 := by
  constructor
  · intro hA
    have hStat := gaussianGenerator_gibbsState_eq_zero hQ (pauliProposals L)
      (pauliProposals_isHermitian L)
    exact scalar_of_gibbsGaussianPauliCommutatorEnergy_eq_zero L hQ A
      (gaussianCommutatorEnergy_eq_zero_of_stationary_kernel hQ (pauliProposals L) A hStat hA)
  · rintro ⟨c, rfl⟩
    exact gaussianHeisenberg_smul_one hQ (pauliProposals L) c

/-- Scalar kernel of the exact observable generator at all finite TFIM parameters. -/
theorem tfimGaussianHeisenberg_eq_zero_iff (L : ℕ) (b : Boundary) (K g : ℝ)
    (A : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
    tfimGaussianHeisenberg L b K g A = 0 ↔ ∃ c : ℂ, A = c • 1 :=
  gaussianPauliHeisenberg_eq_zero_iff L (hamiltonian_isHermitian L b K g) A

end TFIMCKG
