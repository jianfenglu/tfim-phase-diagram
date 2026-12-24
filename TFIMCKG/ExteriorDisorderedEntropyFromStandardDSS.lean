module
public import TFIMCKG.ExteriorDisorderedEntropyFromBGPoisson
public import TFIMCKG.DisorderedDSSSimpleGraph

/-! Native disordered-side endpoints from literal BG continuum FK
sharpness and the standard finite simple-graph single-site DSS theorem.
No separate labelled-graph covariance hypothesis is required. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

theorem exterior_original_disordered_MLSI_from_BG_Poisson_and_standard_DSS
    (K g c Cp : ℝ) (hK : 0≤K) (hg : 0<g) (hsub : K<tfimThermalCriticalCoupling g)
    (hc : 0≤c) (hCp : 0≤Cp)
    (hχ : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (hCDL : EntropyFlowCDLSinglePairBound c) (hProd : EntropyFlowProductGrossBound Cp) :
    ∃ a : ℝ,0<a ∧ ∀ (L : ℕ) (b : Boundary),
      let Q := hamiltonian L b K g
      let hQ := hamiltonian_isHermitian L b K g
      ∀ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        a*umegakiEntropy ρ (gibbsDensity Q hQ)≤gaussianEntropyProduction hQ (pauliProposals L) ρ :=
  exterior_original_disordered_MLSI_from_BG_Poisson_free_sharpness K g c Cp hK hg hsub hc hCp
    hχ (disorderedFiniteDSS_of_standard_single_site hDSS) hCDL hProd

theorem exterior_original_disordered_closed_entropy_decay_from_BG_Poisson_and_standard_DSS
    (K g c Cp : ℝ) (hK : 0≤K) (hg : 0<g) (hsub : K<tfimThermalCriticalCoupling g)
    (hc : 0≤c) (hCp : 0≤Cp)
    (hχ : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (hCDL : EntropyFlowCDLSinglePairBound c) (hProd : EntropyFlowProductGrossBound Cp) :
    ∃ a : ℝ,0<a ∧ ∀ (L : ℕ) (b : Boundary),
      let Q := hamiltonian L b K g
      let hQ := hamiltonian_isHermitian L b K g
      let σ := gibbsDensity Q hQ
      ∀ (ρ : SpinCutMatrix (Site L)),ρ.PosSemidef → ρ.trace=1 → ∀ t≥0,
        exteriorEntropyClosed (gaussianStateEvolution hQ (pauliProposals L) t ρ) σ≤
          Real.exp (-a*t)*exteriorEntropyClosed ρ σ :=
  exterior_original_disordered_closed_entropy_decay_from_BG_Poisson_free_sharpness K g c Cp hK hg hsub hc hCp
    hχ (disorderedFiniteDSS_of_standard_single_site hDSS) hCDL hProd

end TFIMCKG
