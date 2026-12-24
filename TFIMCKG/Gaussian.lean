module

public import TFIMCKG.Gibbs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.Normed

/-! Literal Gaussian CKG state-generator formula from §1. The Bohr multiplier
implements the finite-dimensional spectral action of the commutator with Q. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real-time Heisenberg evolution (e^{itQ} A e^{-itQ}). -/
def heisenbergTime (Q A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • Q) * A *
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • Q)

@[simp] theorem heisenbergTime_zero (Q A : Matrix n n ℂ) :
    heisenbergTime Q A 0 = A := by
  simp [heisenbergTime]

/-- The real-time exponential of a Hermitian Hamiltonian is unitary. -/
theorem heisenbergExp_conjTranspose_mul (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((Complex.I * (t : ℂ)) • Q))ᴴ *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • Q) = 1 := by
  let A : Matrix n n ℂ := (Complex.I * (t : ℂ)) • Q
  change (NormedSpace.exp A)ᴴ * NormedSpace.exp A = 1
  have hA : Aᴴ = -A := by
    dsimp [A]
    simp [Matrix.conjTranspose_smul, hQ.eq]
  rw [← Matrix.exp_conjTranspose, hA, ← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left]
  simp

/-- Apply (f) to the Bohr differences of a Hermitian (Q). Equal-frequency
matrix entries receive exactly the same coefficient, including degeneracies. -/
def bohrMultiplier {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (f : ℝ → ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let B := Uᴴ * A * U
  U * (Matrix.of fun i j => f (hQ.eigenvalues i - hQ.eigenvalues j) * B i j) * Uᴴ

/-- Exact Fourier normalization in the manuscript's Gaussian proposals. -/
def gaussianNormalization : ℝ :=
  Real.rpow (2 / Real.pi) (1 / 4) / Real.sqrt (2 * Real.pi)

/-- The proposal (J_{x,a}(z)) of the manuscript's Gaussian sampler. -/
def gaussianJump (Q S : Matrix n n ℂ) (z : ℝ) : Matrix n n ℂ :=
  ∫ θ : ℝ, ((gaussianNormalization : ℂ) *
    Complex.exp (-((θ : ℂ)^2) - Complex.I * (z : ℂ) * (θ : ℂ))) •
      heisenbergTime Q S θ

/-- The Gaussian transition weight, with the prescribed energy shift (+1). -/
def gaussianWeight (z : ℝ) : ℝ :=
  Real.exp (-((z + 1)^2) / 2)

theorem gaussianWeight_pos (z : ℝ) : 0 < gaussianWeight z :=
  Real.exp_pos _

/-- Sum of the weighted (J^*J) terms for an indexed finite proposal family. -/
def gaussianRateOperator {ι : Type*} [Fintype ι] (Q : Matrix n n ℂ)
    (proposals : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a : ι, ∫ z : ℝ, gaussianWeight z •
    ((gaussianJump Q (proposals a) z)ᴴ * gaussianJump Q (proposals a) z)

/-- The coherent correction ((i/2)	anh(mathrm{ad}_Q/4)T). -/
def gaussianCoherent {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (proposals : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  (Complex.I / 2) •
    bohrMultiplier hQ (fun ω => (Real.tanh (ω / 4) : ℂ))
      (gaussianRateOperator Q proposals)

/-- The Gaussian CKG generator acting on states, with one term per proposal.
This is a matrix-valued definition; trace preservation and detailed balance
are separate theorems. -/
def gaussianGenerator {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (proposals : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  let H := gaussianCoherent hQ proposals
  (-Complex.I) • (H * ρ - ρ * H) +
    ∑ a : ι, ∫ z : ℝ,
      let J := gaussianJump Q (proposals a) z
      let T := Jᴴ * J
      gaussianWeight z • (J * ρ * Jᴴ - (1 / 2 : ℂ) • (T * ρ + ρ * T))

/-- The three equally weighted single-site Pauli proposals at each site. -/
def pauliProposals (L : ℕ) (a : Site L × Fin 3) :
    Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
  Fin.cases (pauliX a.1) (fun i => Fin.cases (pauliY a.1) (fun _ => pauliZ a.1) i) a.2

@[simp] theorem pauliProposals_zero (L : ℕ) (x : Site L) :
    pauliProposals L (x, 0) = pauliX x := rfl

@[simp] theorem pauliProposals_one (L : ℕ) (x : Site L) :
    pauliProposals L (x, 1) = pauliY x := rfl

@[simp] theorem pauliProposals_two (L : ℕ) (x : Site L) :
    pauliProposals L (x, 2) = pauliZ x := rfl

/-- The exact dimensionless Gaussian CKG generator for the finite TFIM. -/
def tfimGaussianGenerator (L : ℕ) (b : Boundary) (K g : ℝ) :
    Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ →
      Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
  gaussianGenerator (hamiltonian_isHermitian L b K g) (pauliProposals L)

end TFIMCKG
