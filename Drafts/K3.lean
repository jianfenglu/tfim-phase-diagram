module

public import TFIMCKG.NewResults.Providers.K3

public section

open scoped Matrix MatrixOrder ComplexOrder

namespace TFIMCKG

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem tfim_exponential_rates (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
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
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact TFIMCKG.tfim_exponential_rates_proof K g hK hg
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end TFIMCKG
-- FROZEN_ANCHOR_SUFFIX_END
