module
public import TFIMCKG.DisorderedSimonSpatialDecay
public import TFIMCKG.ExteriorOriginalDisorderedClosedDecay

/-! The original sampler's strict disordered endpoint using the precise
external static sharpness input (finite susceptibility), rather than a
separate spatial exponential-decay input. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

theorem exterior_original_disordered_MLSI_from_susceptibility_sharpness
    (K g c Cp : ℝ) (hK : 0≤K) (hg : 0<g) (hsub : K<tfimThermalCriticalCoupling g)
    (hc : 0≤c) (hCp : 0≤Cp)
    (hχ : DisorderedPositiveFieldSusceptibilitySharpness) (hDSS : DisorderedFiniteDSS)
    (hCDL : EntropyFlowCDLSinglePairBound c) (hProd : EntropyFlowProductGrossBound Cp) :
    ∃ a : ℝ,0<a ∧ ∀ (L : ℕ) (b : Boundary),
      let Q := hamiltonian L b K g
      let hQ := hamiltonian_isHermitian L b K g
      ∀ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        a*umegakiEntropy ρ (gibbsDensity Q hQ)≤gaussianEntropyProduction hQ (pauliProposals L) ρ := by
  obtain ⟨ξ,hξ,hBG⟩ := disorderedFreeSquareBG_of_infiniteSusceptibility K g hK hg (hχ K g hK hg hsub)
  exact exterior_original_disordered_MLSI K g (Real.exp (2*g)*2) ξ c Cp hK hg
    (mul_pos (Real.exp_pos _) (by norm_num)) hξ hc hCp hBG hDSS hCDL hProd

theorem exterior_original_disordered_closed_entropy_decay_from_susceptibility_sharpness
    (K g c Cp : ℝ) (hK : 0≤K) (hg : 0<g) (hsub : K<tfimThermalCriticalCoupling g)
    (hc : 0≤c) (hCp : 0≤Cp)
    (hχ : DisorderedPositiveFieldSusceptibilitySharpness) (hDSS : DisorderedFiniteDSS)
    (hCDL : EntropyFlowCDLSinglePairBound c) (hProd : EntropyFlowProductGrossBound Cp) :
    ∃ a : ℝ,0<a ∧ ∀ (L : ℕ) (b : Boundary),
      let Q := hamiltonian L b K g
      let hQ := hamiltonian_isHermitian L b K g
      let σ := gibbsDensity Q hQ
      ∀ (ρ : SpinCutMatrix (Site L)),ρ.PosSemidef → ρ.trace=1 → ∀ t≥0,
        exteriorEntropyClosed (gaussianStateEvolution hQ (pauliProposals L) t ρ) σ≤
          Real.exp (-a*t)*exteriorEntropyClosed ρ σ := by
  obtain ⟨ξ,hξ,hBG⟩ := disorderedFreeSquareBG_of_infiniteSusceptibility K g hK hg (hχ K g hK hg hsub)
  exact exterior_original_disordered_closed_entropy_decay K g (Real.exp (2*g)*2) ξ c Cp hK hg
    (mul_pos (Real.exp_pos _) (by norm_num)) hξ hc hCp hBG hDSS hCDL hProd

end TFIMCKG
