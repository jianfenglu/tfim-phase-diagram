module
public import TFIMCKG.ExteriorOriginalDisorderedMLSI
public import TFIMCKG.EntropyFlowNativeClosedDecay

/-! Uniform entropy decay for the original strict-disordered Gaussian
CKG evolution, also for singular initial density matrices. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

theorem exterior_original_disordered_closed_entropy_decay
    (K g C ξ c Cp : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hc : 0≤c) (hCp : 0≤Cp)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS)
    (hCDL : EntropyFlowCDLSinglePairBound c) (hProd : EntropyFlowProductGrossBound Cp) :
    ∃ a : ℝ,0<a ∧ ∀ (L : ℕ) (b : Boundary),
      let Q := hamiltonian L b K g
      let hQ := hamiltonian_isHermitian L b K g
      let σ := gibbsDensity Q hQ
      ∀ (ρ : SpinCutMatrix (Site L)),ρ.PosSemidef → ρ.trace=1 → ∀ t≥0,
        exteriorEntropyClosed (gaussianStateEvolution hQ (pauliProposals L) t ρ) σ≤
          Real.exp (-a*t)*exteriorEntropyClosed ρ σ := by
  obtain ⟨a,ha,hMLSI⟩ :=
    exterior_original_disordered_MLSI K g C ξ c Cp hK hg hC hξ hc hCp hBG hDSS hCDL hProd
  refine ⟨a,ha,?_⟩
  intro L b Q hQ σ ρ hρ htr t ht
  exact gaussian_closedEntropy_exp_decay_of_faithful_MLSI hQ (pauliProposals L)
    (pauliProposals_isHermitian L) a (hMLSI L b) ρ hρ htr ht

end TFIMCKG
