module
public import TFIMCKG.ClassicalQuantumMLSI
public import TFIMCKG.EntropyFlowNativeClosedDecay

/-! Original zero-transverse-field Gaussian CKG on both square-lattice
boundary carriers, with volume-uniform rates provided by the classical
heat-bath MLSI hypothesis for the chosen boundary. The quantum trial
density need not be diagonal or faithful in the decay statement. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-- The exact per-site zero-field Ising heat-bath MLSI, uniform in lattice
length for the selected boundary. Its validity in a classical parameter
region is a separate input, not part of the quantum transfer. -/
def UniformClassicalHeatBathMLSI (b : Boundary) (K α : ℝ) : Prop :=
  ∀ L : ℕ, HasClassicalHeatBathMLSI (L:=L) b K α

theorem tfim_zero_field_uniform_original_MLSI (K α : ℝ) (hα : 0<α) :
    ∃ a : ℝ,0<a ∧ ∀ (b : Boundary),UniformClassicalHeatBathMLSI b K α →
      ∀ (L : ℕ) (ρ : FaithfulDensityMatrix (ClassicalConfiguration L)),
        let Q := hamiltonian L b K 0
        let hQ := hamiltonian_isHermitian L b K 0
        a*umegakiEntropy ρ (gibbsDensity Q hQ)≤gaussianEntropyProduction hQ (pauliProposals L) ρ := by
  obtain ⟨c,hc,h⟩ := tfim_zero_field_heatBath_MLSI_lower K
  refine ⟨min (c*α) (2*classicalSingleFlipRate 0),?_,?_⟩
  · exact lt_min (mul_pos hc hα) (mul_pos (by norm_num) (classicalSingleFlipRate_pos 0))
  · intro b hHB L ρ
    exact h L b α (hHB L) ρ

theorem tfim_zero_field_uniform_original_closed_entropy_decay (K α : ℝ) (hα : 0<α) :
    ∃ a : ℝ,0<a ∧ ∀ (b : Boundary),UniformClassicalHeatBathMLSI b K α →
      ∀ (L : ℕ),
      let Q := hamiltonian L b K 0
      let hQ := hamiltonian_isHermitian L b K 0
      let σ := gibbsDensity Q hQ
      ∀ (ρ : SpinCutMatrix (Site L)),ρ.PosSemidef → ρ.trace=1 → ∀ t≥0,
        exteriorEntropyClosed (gaussianStateEvolution hQ (pauliProposals L) t ρ) σ≤
          Real.exp (-a*t)*exteriorEntropyClosed ρ σ := by
  obtain ⟨a,ha,hMLSI⟩ := tfim_zero_field_uniform_original_MLSI K α hα
  refine ⟨a,ha,?_⟩
  intro b hHB L Q hQ σ ρ hρ htr t ht
  exact gaussian_closedEntropy_exp_decay_of_faithful_MLSI hQ (pauliProposals L)
    (pauliProposals_isHermitian L) a (hMLSI b hHB L) ρ hρ htr ht

end TFIMCKG
