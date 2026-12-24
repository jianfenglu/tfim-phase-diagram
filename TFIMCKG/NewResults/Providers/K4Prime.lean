module

public import TFIMCKG.GaussianExactGap
public import TFIMCKG.EntropyProduction
public import TFIMCKG.FieldCutPhaseBoundary
public import TFIMCKG.DisorderedBGPoissonSusceptibility
public import TFIMCKG.DisorderedDSSSimpleGraph
import TFIMCKG.NewResults.Providers.K8
import TFIMCKG.NewResults.Providers.K9
import TFIMCKG.NewResults.Assembly.Critical

/-! Theorem 2.11 under the two stated inputs. Use the same exponent for
the gap and the trace clock and pay two more powers for entropy. -/

public section

open scoped Matrix ComplexOrder

namespace TFIMCKG

theorem tfim_critical_polynomial_rates_from_BG_and_DSS_proof
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary),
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
                (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix) / 2 ≤ ε :=
  tfim_critical_polynomial_rates_of_inputs rod_critical_polynomial_gap_from_BG_and_DSS_proof
    tfim_critical_rod_comparison_from_BG_and_DSS_proof hBG hDSS g hg

end TFIMCKG
