module

public import TFIMCKG.NewResults.Erasure.Whole
public import TFIMCKG.NewResults.Assembly.Terminal
public import TFIMCKG.NewResults.Interpolation.Uniform

/-! Application of whole-square erasure. These conditional reductions
expose the remaining analytic estimates. Neither is a sealed endpoint. -/

public section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder

/-- All three rate conclusions of Corollary 2.12 from a single filter
with the moment and upper boundary estimates of L.2.2. -/
theorem tfim_exponential_rates_from_strip_of_inputs (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (h : TFIMFilteredStripBounds K g) :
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
    (tfim_shortRootEstimate_of_inputs (tfim_filteredProposalEstimate_of_inputs h))
    (tfim_wholeErasure K g)

/-- Critical quantum comparison after the strip and terminal estimates. -/
theorem tfim_rod_comparison_from_strip_of_inputs (g : ℝ) (hg : 0 < g)
    (h : TFIMFilteredStripBounds (tfimThermalCriticalCoupling g) g)
    (f : TFIMTerminalFlipEstimate (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow (min 1 (rodHeatBathGap L b K g
        (by rcases hadm with h | h <;> omega) hg) / ((L : ℝ)^2 + 2)) C ≤
          tfimGaussianKMSGap L b K g :=
  tfim_rod_comparison_of_inputs g hg
    (tfim_rod_positive_tests_of_inputs _ g hg
      (tfim_shortRootEstimate_of_inputs (tfim_filteredProposalEstimate_of_inputs h))
      (tfim_wholeErasure _ g) f)

end TFIMCKG
