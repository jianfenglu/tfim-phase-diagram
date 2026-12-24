module
public import TFIMCKG.DisorderedBGCenteredSpatialLimit
public import TFIMCKG.ExteriorOriginalDisorderedClosedDecay

/-! Exact fast endpoint with the BG contract replaced by exponential
spatial decay of the actual free centered thermodynamic Born limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

theorem exterior_original_disordered_MLSI_from_centered_spatial
    (K g C ξ c Cp : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hc : 0≤c) (hCp : 0≤Cp)
    (hS : DisorderedCenteredSpatialDecay K g C ξ) (hDSS : DisorderedFiniteDSS)
    (hCDL : EntropyFlowCDLSinglePairBound c) (hProd : EntropyFlowProductGrossBound Cp) :
    ∃ a : ℝ,0<a ∧ ∀ (L : ℕ) (b : Boundary),
      let Q := hamiltonian L b K g
      let hQ := hamiltonian_isHermitian L b K g
      ∀ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        a*umegakiEntropy ρ (gibbsDensity Q hQ)≤gaussianEntropyProduction hQ (pauliProposals L) ρ :=
  exterior_original_disordered_MLSI K g (Real.exp (2*g)*C) ξ c Cp hK hg
    (mul_pos (Real.exp_pos _) hC) hξ hc hCp
    (disorderedFreeSquareBG_of_centeredSpatial K g C ξ hK hg hS) hDSS hCDL hProd

theorem exterior_original_disordered_closed_entropy_decay_from_centered_spatial
    (K g C ξ c Cp : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hc : 0≤c) (hCp : 0≤Cp)
    (hS : DisorderedCenteredSpatialDecay K g C ξ) (hDSS : DisorderedFiniteDSS)
    (hCDL : EntropyFlowCDLSinglePairBound c) (hProd : EntropyFlowProductGrossBound Cp) :
    ∃ a : ℝ,0<a ∧ ∀ (L : ℕ) (b : Boundary),
      let Q := hamiltonian L b K g
      let hQ := hamiltonian_isHermitian L b K g
      let σ := gibbsDensity Q hQ
      ∀ (ρ : SpinCutMatrix (Site L)),ρ.PosSemidef → ρ.trace=1 → ∀ t≥0,
        exteriorEntropyClosed (gaussianStateEvolution hQ (pauliProposals L) t ρ) σ≤
          Real.exp (-a*t)*exteriorEntropyClosed ρ σ :=
  exterior_original_disordered_closed_entropy_decay K g (Real.exp (2*g)*C) ξ c Cp hK hg
    (mul_pos (Real.exp_pos _) hC) hξ hc hCp
    (disorderedFreeSquareBG_of_centeredSpatial K g C ξ hK hg hS) hDSS hCDL hProd

end TFIMCKG
