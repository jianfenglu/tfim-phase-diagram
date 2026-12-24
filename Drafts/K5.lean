module

public import TFIMCKG.NewResults.Providers.K5

public section

open scoped Matrix ComplexOrder

namespace TFIMCKG

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem tfim_critical_two_sided_from_BG_and_DSS
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    (∃ A : ℝ,0<A ∧ ∀ (L : ℕ) (b : Boundary),8≤L →
      let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
      let η := A*Real.log ((L:ℝ)+2)^2/(L:ℝ)^2
      tfimGaussianKMSGap L b K g≤η ∧
      (∀ α : ℝ,(∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        α*umegakiEntropy ρ σ≤gaussianEntropyProduction (hamiltonian_isHermitian L b K g)
          (pauliProposals L) ρ) → α≤2*η) ∧
      (∀ t : ℝ,0≤t → (∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
        ρ.PosSemidef → ρ.trace=1 → matrixTraceNorm
          (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ-σ.matrix)/2≤1/4) →
        Real.log 2 / η≤t)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤ tfimGaussianKMSGap L b K g ∧
      (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        c * Real.rpow ((L : ℝ) + 2) (-C - 2) *
          umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
            gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℝ,
        c⁻¹ * Real.rpow ((L : ℝ) + 2) C *
          ((L : ℝ)^2 / 2 * (Real.log 2 + 4*K + 2*g) + Real.log (1 / (2*ε))) ≤ t →
        ∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
          ρ.PosSemidef → ρ.trace = 1 →
            matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
              (pauliProposals L) t ρ -
                (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix) / 2 ≤ ε) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact TFIMCKG.tfim_critical_two_sided_from_BG_and_DSS_proof hBG hDSS g hg
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end TFIMCKG
-- FROZEN_ANCHOR_SUFFIX_END
