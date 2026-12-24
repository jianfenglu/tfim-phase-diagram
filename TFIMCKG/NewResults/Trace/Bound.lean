module

public import TFIMCKG.TraceMixing
public import TFIMCKG.EntropyFinite
public import Mathlib.Analysis.Matrix.Order
import TFIMCKG.NewResults.Trace.Initial
import TFIMCKG.NewResults.Trace.Dual
import TFIMCKG.NewResults.Trace.Decay
import TFIMCKG.PhysicalSemigroupTraceDual

/-! Proposition 2.6(v) with an arbitrary Hermitian Hamiltonian and
a positive lower bound on the Gibbs density. -/

public section

open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

namespace TFIMCKG

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]

/-- A Rayleigh lower bound for the centered generator gives uniform trace
decay, including for singular initial density matrices. -/
theorem gaussian_trace_decay_of_rayleigh {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι → Matrix n n ℂ) (hp : ∀ i, (p i).IsHermitian) (δ : ℝ)
    (hgap : ∀ x, inner ℂ (gaussianVectorizeEquiv n (gibbsSqrt Q hQ)) x = 0 →
      δ * ‖x‖^2 ≤ -(inner ℂ x (gaussianVectorGenerator hQ p x)).re)
    {m : ℝ} (hm : 0 < m) (hf : m • (1 : Matrix n n ℂ) ≤ (gibbsDensity Q hQ).matrix)
    (t : ℝ) (ht : 0 ≤ t) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    matrixTraceNorm (gaussianStateEvolution hQ p t ρ - (gibbsDensity Q hQ).matrix) / 2 ≤
      (1 / 2 : ℝ) * Real.sqrt m⁻¹ * Real.exp (-δ * t) := by
  let σ := (gibbsDensity Q hQ).matrix
  let T := gaussianStateEvolution hQ p t
  have hσ : T σ = σ := gaussianStateEvolution_gibbs hQ p hp t
  have h0 : (ρ - σ).trace = 0 := by
    rw [Matrix.trace_sub, htr, show σ.trace = 1 from (gibbsDensity Q hQ).trace_one, sub_self]
  have h := (matrixTraceNorm_le_norm_gaussianStateWeightEquiv Q hQ (T (ρ - σ))).trans
    ((gaussian_weighted_decay_of_rayleigh hQ p hp δ t ht hgap _ h0).trans
      (mul_le_mul_of_nonneg_left
        (norm_gaussianStateWeightEquiv_sub_gibbs_le_sqrt_inv Q hQ hm hf ρ hρ htr)
        (Real.exp_pos _).le))
  rw [map_sub, hσ, ← neg_mul] at h
  calc
    _ ≤ Real.exp (-δ * t) * Real.sqrt m⁻¹ / 2 := div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

end TFIMCKG
