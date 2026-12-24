module
public import TFIMCKG.CriticalTFIMDarkHeatEndpoint

/-! The optional sharper critical bound for the original Gaussian sampler.
In contrast to the conditional criterion, no propagation estimate is
assumed: the genuine native heat moments supply it internally. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix ComplexOrder

theorem tfim_critical_three_rates_logTwo_at_fixed_field {g : ℝ} (hg : 0≤g) :
    let K := tfimThermalCriticalCoupling g
    ∃ A : ℝ,0<A ∧ ∀ (L : ℕ) (b : Boundary),8≤L →
      let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
      let η := A*Real.log ((L:ℝ)+2)^2/(L:ℝ)^2
      tfimGaussianKMSGap L b K g≤η ∧
      (∀ α : ℝ,(∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        α*umegakiEntropy ρ σ≤gaussianEntropyProduction (hamiltonian_isHermitian L b K g)
          (pauliProposals L) ρ) → α≤2*η) ∧
      (∀ t : ℝ,0≤t → (∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
        ρ.PosSemidef → ρ.trace=1 → matrixTraceNorm
          (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ-σ.matrix)/2≤1/4) →
        Real.log 2 / η≤t) :=
  tfim_critical_three_rates_logTwo_of_separated_heat hg
    (tfim_separated_native_heat_moments (tfimThermalCriticalCoupling g) g)

end TFIMCKG
