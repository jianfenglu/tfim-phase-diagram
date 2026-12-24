module
public import TFIMCKG.FieldCutShortSlabNonempty
public import TFIMCKG.CriticalSimonLinearSusceptibility
/-! Unconditional critical and near-critical CKG conclusions, now that
every horizontal thermal ordering set has a finite witness. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical Matrix ComplexOrder

theorem tfim_thermalCriticalCoupling_pos {g : ℝ} (hg : 0≤g) :
    0 < tfimThermalCriticalCoupling g :=
  critical_thermalThreshold_pos_simon hg (tfim_thermalOrderedSet_nonempty g hg)

theorem tfim_critical_three_rates_at_fixed_field {g : ℝ} (hg : 0≤g) :
    let K := tfimThermalCriticalCoupling g
    ∃ A : ℝ, 0 < A ∧ ∀ (L : ℕ) (b : Boundary), 8 ≤ L →
      let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
      let η := A * Real.log ((L:ℝ)+2)^6 / (L:ℝ)^2
      tfimGaussianKMSGap L b K g ≤ η ∧
      (∀ α : ℝ, (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        α * umegakiEntropy ρ σ ≤ gaussianEntropyProduction (hamiltonian_isHermitian L b K g)
          (pauliProposals L) ρ) → α ≤ 2 * η) ∧
      (∀ t : ℝ, 0 ≤ t → (∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
        ρ.PosSemidef → ρ.trace=1 → matrixTraceNorm
          (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ-σ.matrix)/2 ≤ 1/4) →
        Real.log 2 / η ≤ t) :=
  tfim_critical_three_rates_of_thermalThreshold_simon hg (tfim_thermalOrderedSet_nonempty g hg)

theorem tfim_near_critical_infimum_at_fixed_field {g : ℝ} (hg : 0≤g) :
    let K := tfimThermalCriticalCoupling g
    ∃ D>(0:ℝ),∀ N:ℕ,∃ δ₀>(0:ℝ),∀ δ:ℝ,0<δ→δ≤δ₀→∀ b:Boundary,
      let η:=D*δ*Real.log (1/δ)^5
      sInf {a:ℝ | ∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧ a=tfimGaussianKMSGap L b (K-δ) g} ≤η ∧
      sInf {a:ℝ | ∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧ a=tfimGaussianOrdinaryMLSI L b (K-δ) g} ≤2*η :=
  tfim_near_critical_infimum_at_thermalThreshold_simon hg (tfim_thermalOrderedSet_nonempty g hg)

theorem tfim_criticalTimeSusceptibility_linear_at_fixed_field {g : ℝ} (hg : 0<g) (R : ℕ) :
    let K := tfimThermalCriticalCoupling g
    (R:ℝ)/(4*K) ≤ criticalTimeSusceptibility (2*R+1) .free K g (criticalBoxCenter R) :=
  criticalTimeSusceptibility_linear_of_thermalThreshold hg (tfim_thermalOrderedSet_nonempty g hg.le) R

theorem tfim_criticalPeriodicSusceptibility_diverges_at_fixed_field {g : ℝ} (hg : 0<g) :
    Tendsto (fun L : ℕ => criticalTimeSusceptibility (L+1) .periodic
      (tfimThermalCriticalCoupling g) g (0,0)) atTop atTop :=
  critical_periodic_susceptibility_divergence_of_thermalThreshold hg
    (tfim_thermalOrderedSet_nonempty g hg.le)

end TFIMCKG
