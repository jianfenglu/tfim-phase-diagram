module

public import TFIMCKG.GaussianExactGap
public import TFIMCKG.EntropyProduction
public import Mathlib.Analysis.Matrix.Order
import TFIMCKG.NewResults.Trace.Bound
import TFIMCKG.NewResults.Trace.Floor

/-! Proposition 2.6(v) specialized to the TFIM with the volume estimate
of Appendix L.5. The general estimate is in `Trace.Bound`. -/

public section

open scoped Matrix MatrixOrder ComplexOrder

namespace TFIMCKG

theorem tfim_trace_distance_decay_proof (L : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 ≤ g) (hL : 0 < L)
    (t : ℝ) (ht : 0 ≤ t) (ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
      (pauliProposals L) t ρ - (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix) / 2 ≤
      (1 / 2 : ℝ) * Real.exp ((L : ℝ)^2 * (Real.log 2 + 4*K + 2*g) / 2) *
        Real.exp (-tfimGaussianKMSGap L b K g * t) :=
    by
  have h := gaussian_trace_decay_of_rayleigh (hamiltonian_isHermitian L b K g)
    (pauliProposals L) (pauliProposals_isHermitian L) (tfimGaussianKMSGap L b K g)
    (tfimGaussianKMSGap_characterization L b K g hL).2.2.1 (Real.exp_pos _)
    (tfim_exp_neg_volume_smul_one_le_gibbsDensity L b K g hK hg) t ht ρ hρ htr
  have hs (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
      sq, ← Real.exp_add, add_halves]
  rw [Real.exp_neg, inv_inv, hs] at h
  exact h

end TFIMCKG
