module

public import TFIMCKG.GaussianLinearity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The exact observable generator and its trace duality with the state generator. -/

@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator

variable {n : Type*} [Fintype n]

/-- The observable dissipator for a single Gaussian jump. -/
def heisenbergJumpDissipator (J A : Matrix n n ℂ) : Matrix n n ℂ :=
  Jᴴ * A * J - (1 / 2 : ℂ) • ((Jᴴ * J) * A + A * (Jᴴ * J))

/-- The Gaussian CKG generator on observables, with the same frequency weights and
coherent correction as the integral generator on states. -/
def gaussianHeisenberg {ι : Type*} [Fintype ι] [DecidableEq n] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (proposals : ι → Matrix n n ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  let H := gaussianCoherent hQ proposals
  Complex.I • (H * A - A * H) +
    ∑ a : ι, ∫ z : ℝ, gaussianWeight z • heisenbergJumpDissipator (gaussianJump Q (proposals a) z) A

private theorem trace_dual_jump (J A ρ : Matrix n n ℂ) :
    (A * (J * ρ * Jᴴ - (1 / 2 : ℂ) • ((Jᴴ * J) * ρ + ρ * (Jᴴ * J)))).trace =
      (heisenbergJumpDissipator J A * ρ).trace := by
  have h₁ : (A * (J * ρ * Jᴴ)).trace = (Jᴴ * A * J * ρ).trace := by
    rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm _ Jᴴ]
    simp only [mul_assoc]
  have h₂ : (A * ((Jᴴ * J) * ρ)).trace = (A * (Jᴴ * J) * ρ).trace := by simp only [mul_assoc]
  have h₃ : (A * (ρ * (Jᴴ * J))).trace = ((Jᴴ * J) * A * ρ).trace := by
    rw [Matrix.trace_mul_cycle', ← mul_assoc]
  simp only [heisenbergJumpDissipator, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_add, add_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, h₁, h₂, h₃]
  rw [add_comm]

private theorem trace_dual_commutator (H A ρ : Matrix n n ℂ) :
    (A * ((-Complex.I) • (H * ρ - ρ * H))).trace =
      ((Complex.I • (H * A - A * H)) * ρ).trace := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, Matrix.trace_sub,
    Matrix.trace_smul, ← mul_assoc A H, Matrix.trace_mul_cycle' A ρ H, mul_assoc H A,
    smul_eq_mul]
  ring

variable [DecidableEq n]

/-- Bilinear trace duality for arbitrary operators, without requiring either operator
to be Hermitian or positive. The frequency integrals commute with the trace pairings
by the integrability of both literal dissipators. -/
theorem trace_mul_gaussianGenerator {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (proposals : ι → Matrix n n ℂ) (A ρ : Matrix n n ℂ) :
    (A * gaussianGenerator hQ proposals ρ).trace = (gaussianHeisenberg hQ proposals A * ρ).trace := by
  let D (J : Matrix n n ℂ) :=
    J * ρ * Jᴴ - (1 / 2 : ℂ) • ((Jᴴ * J) * ρ + ρ * (Jᴴ * J))
  let F (a : ι) (z : ℝ) := gaussianWeight z • D (gaussianJump Q (proposals a) z)
  let G (a : ι) (z : ℝ) :=
    gaussianWeight z • heisenbergJumpDissipator (gaussianJump Q (proposals a) z) A
  let l : Matrix n n ℂ →L[ℂ] ℂ :=
    ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ A)).toContinuousLinearMap
  let r : Matrix n n ℂ →L[ℂ] ℂ :=
    ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulRight ℂ ρ)).toContinuousLinearMap
  have hid (a : ι) (z : ℝ) : l (F a z) = r (G a z) := by
    change (A * F a z).trace = (G a z * ρ).trace
    simp only [F, G, D, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, trace_dual_jump]
  have hD (a : ι) : (A * (∫ z : ℝ, F a z)).trace = ((∫ z : ℝ, G a z) * ρ).trace := by
    change l (∫ z : ℝ, F a z) = r (∫ z : ℝ, G a z)
    calc
      _ = ∫ z : ℝ, l (F a z) := by
        symm
        apply l.integral_comp_comm
        exact integrable_weighted_gaussianJump hQ (proposals a) D (by dsimp [D]; fun_prop)
      _ = ∫ z : ℝ, r (G a z) := by simp only [hid]
      _ = _ := by
        apply r.integral_comp_comm
        exact integrable_weighted_gaussianJump hQ (proposals a)
          (fun J => heisenbergJumpDissipator J A) (by unfold heisenbergJumpDissipator; fun_prop)
  let H := gaussianCoherent hQ proposals
  change (A * ((-Complex.I) • (H * ρ - ρ * H) + ∑ a, ∫ z : ℝ, F a z)).trace =
    ((Complex.I • (H * A - A * H) + ∑ a, ∫ z : ℝ, G a z) * ρ).trace
  simp only [mul_add, add_mul, Matrix.trace_add, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sum, hD, trace_dual_commutator]

/-- The Gaussian CKG observable generator annihilates the identity. -/
@[simp] theorem gaussianHeisenberg_one {ι : Type*} [Fintype ι] {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (proposals : ι → Matrix n n ℂ) : gaussianHeisenberg hQ proposals 1 = 0 := by
  simp [gaussianHeisenberg, heisenbergJumpDissipator, ← two_smul ℂ, smul_smul]

/-- The exact TFIM Gaussian CKG generator acting on observables. -/
def tfimGaussianHeisenberg (L : ℕ) (b : Boundary) (K g : ℝ) :
    Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ →
      Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
  gaussianHeisenberg (hamiltonian_isHermitian L b K g) (pauliProposals L)

/-- The finite trace adjunction for the exact TFIM sampler. -/
theorem trace_mul_tfimGaussianGenerator (L : ℕ) (b : Boundary) (K g : ℝ)
    (A ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) :
    (A * tfimGaussianGenerator L b K g ρ).trace = (tfimGaussianHeisenberg L b K g A * ρ).trace :=
  trace_mul_gaussianGenerator _ _ _ _

end TFIMCKG
