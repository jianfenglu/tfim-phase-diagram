module

public import Mathlib.Analysis.Matrix.Order
public import TFIMCKG.GaussianExactGap
public import TFIMCKG.EntropyProduction
import TFIMCKG.NewResults.Interpolation.Filtered
import TFIMCKG.NewResults.Erasure.Whole

/-! Corollary 2.12. Apply the uniform (L.3) estimate and whole-square
erasure before passing to the three rates. No critical comparison is needed. -/

public section

open scoped Matrix MatrixOrder ComplexOrder

namespace TFIMCKG

theorem tfim_exponential_rates_proof (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      Real.exp (-C * ((L : ℝ) + 1)) ≤ tfimGaussianKMSGap L b K g ∧
      (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        Real.exp (-C * ((L : ℝ) + 1)) *
          umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
            gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℝ,
        Real.exp (C * ((L : ℝ) + 1)) * (1 + Real.log ε⁻¹) ≤ t →
        ∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
          ρ.PosSemidef → ρ.trace = 1 →
            matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
              (pauliProposals L) t ρ -
                (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix) / 2 ≤ ε :=
  tfim_exponential_from_erasure_of_inputs K g hK hg
    (tfim_shortRootEstimate K g) (tfim_wholeErasure K g)

end TFIMCKG
