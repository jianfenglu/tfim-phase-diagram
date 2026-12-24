module

public import TFIMCKG.Gaussian
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.Ring

/-! Trace preservation at the infinitesimal level for the literal Gaussian CKG sampler. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator

variable {n : Type*} [Fintype n]

/-- Each Lindblad jump has traceless gain minus loss, without any condition on the input matrix. -/
theorem trace_jump_dissipator (J ρ : Matrix n n ℂ) :
    (J * ρ * Jᴴ - (1 / 2 : ℂ) • ((Jᴴ * J) * ρ + ρ * (Jᴴ * J))).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_cycle J ρ Jᴴ,
    Matrix.trace_mul_comm ρ (Jᴴ * J), smul_eq_mul]
  ring

private theorem clm_integral_eq_zero {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {μ : Measure α}
    (φ : E →L[ℂ] ℂ) (F : α → E) (hF : ∀ z, φ (F z) = 0) :
    φ (∫ z, F z ∂μ) = 0 := by
  by_cases hi : Integrable F μ
  · rw [← φ.integral_comp_comm hi]
    simp [hF]
  · simp [integral_undef hi]

/-- A matrix-valued integral of traceless matrices is traceless. This statement does not
need an integrability hypothesis: the Bochner integral is zero off its domain. -/
theorem trace_integral_eq_zero_of_trace_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (F : α → Matrix n n ℂ) (hF : ∀ z, (F z).trace = 0) :
    (∫ z, F z ∂μ).trace = 0 :=
  clm_integral_eq_zero (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap F hF

variable [DecidableEq n]

/-- The exact Gaussian CKG generator has traceless output on every input matrix. -/
@[simp] theorem trace_gaussianGenerator {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (proposals : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    (gaussianGenerator hQ proposals ρ).trace = 0 := by
  unfold gaussianGenerator
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sum]
  rw [Matrix.trace_mul_comm (gaussianCoherent hQ proposals) ρ, sub_self, smul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro a _
  apply trace_integral_eq_zero_of_trace_eq_zero
  intro z
  simp only [Matrix.trace_smul, trace_jump_dissipator, smul_zero]

/-- Specialization to the TFIM Hamiltonian and its three Pauli proposals at each site. -/
@[simp] theorem trace_tfimGaussianGenerator (L : ℕ) (b : Boundary) (K g : ℝ)
    (ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
    (tfimGaussianGenerator L b K g ρ).trace = 0 :=
  trace_gaussianGenerator _ _ _

omit [DecidableEq n] in
/-- Conjugate transpose commutes with the matrix Bochner integral because it is an
invertible real-linear map in finite dimensions. -/
theorem conjTranspose_integral_matrix {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : α → Matrix n n ℂ) :
    (∫ z, F z ∂μ)ᴴ = ∫ z, (F z)ᴴ ∂μ := by
  let e : Matrix n n ℂ ≃ₗ[ℝ] Matrix n n ℂ :=
    { Matrix.conjTransposeAddEquiv n n ℂ with
      map_smul' := by intro r M; exact (Matrix.conjTranspose_smul ..).trans (by simp) }
  exact (e.toContinuousLinearEquiv.integral_comp_comm F).symm

/-- The integrated rate is Hermitian. -/
theorem gaussianRateOperator_isHermitian {ι : Type*} [Fintype ι] (Q : Matrix n n ℂ)
    (proposals : ι → Matrix n n ℂ) : (gaussianRateOperator Q proposals).IsHermitian := by
  unfold Matrix.IsHermitian gaussianRateOperator
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [conjTranspose_integral_matrix]
  congr 1
  ext z : 1
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- The real, odd Bohr multiplier in the Lamb-shift Hamiltonian is skew-Hermitian
on self-adjoint matrices. -/
theorem bohrMultiplier_tanh_skew {Q A : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hA : A.IsHermitian) :
    (bohrMultiplier hQ (fun ω => (Real.tanh (ω / 4) : ℂ)) A)ᴴ =
      -(bohrMultiplier hQ (fun ω => (Real.tanh (ω / 4) : ℂ)) A) := by
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let B := Uᴴ * A * U
  have hB : Bᴴ = B := by simp [B, Matrix.conjTranspose_mul, hA.eq, Matrix.mul_assoc]
  let D := Matrix.of fun i j => ((Real.tanh ((hQ.eigenvalues i - hQ.eigenvalues j) / 4) : ℝ) : ℂ) * B i j
  have hD : Dᴴ = -D := by
    ext i j
    change star (((Real.tanh ((hQ.eigenvalues j - hQ.eigenvalues i) / 4) : ℝ) : ℂ) * B j i) =
      -(((Real.tanh ((hQ.eigenvalues i - hQ.eigenvalues j) / 4) : ℝ) : ℂ) * B i j)
    have hij : star (B j i) = B i j := congrFun (congrFun hB i) j
    rw [star_mul, hij, ← neg_sub (hQ.eigenvalues i), neg_div, Real.tanh_neg]
    simp only [Complex.ofReal_neg, star_neg, Complex.star_def, Complex.conj_ofReal, mul_neg]
    rw [mul_comm]
  change (U * D * Uᴴ)ᴴ = -(U * D * Uᴴ)
  simp [Matrix.conjTranspose_mul, hD, Matrix.mul_assoc]

/-- The coherent Gaussian correction is an actual Hermitian Hamiltonian. -/
theorem gaussianCoherent_isHermitian {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (proposals : ι → Matrix n n ℂ) :
    (gaussianCoherent hQ proposals).IsHermitian := by
  unfold Matrix.IsHermitian gaussianCoherent
  rw [Matrix.conjTranspose_smul, bohrMultiplier_tanh_skew hQ (gaussianRateOperator_isHermitian ..)]
  simp [neg_div, neg_smul]

/-- Conjugate transposition intertwines the Gaussian CKG state generator on every
input, including non-Hermitian matrices. -/
theorem gaussianGenerator_conjTranspose {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (proposals : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    (gaussianGenerator hQ proposals ρ)ᴴ = gaussianGenerator hQ proposals ρᴴ := by
  unfold gaussianGenerator
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (gaussianCoherent_isHermitian hQ proposals).eq,
    Matrix.conjTranspose_sum]
  congr 1
  · rw [← neg_sub, smul_neg, star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_smul]
  · apply Finset.sum_congr rfl
    intro a _
    rw [conjTranspose_integral_matrix]
    congr 1
    ext z : 1
    simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_add, Matrix.mul_assoc, add_comm]

/-- In particular the TFIM Gaussian generator maps Hermitian matrices to Hermitian matrices. -/
theorem tfimGaussianGenerator_isHermitian (L : ℕ) (b : Boundary) (K g : ℝ)
    {ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ} (hρ : ρ.IsHermitian) :
    (tfimGaussianGenerator L b K g ρ).IsHermitian := by
  unfold Matrix.IsHermitian tfimGaussianGenerator
  rw [gaussianGenerator_conjTranspose, hρ.eq]

end TFIMCKG
