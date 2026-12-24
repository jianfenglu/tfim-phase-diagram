module
public import TFIMCKG.ExteriorRegionalManuscriptEntropyPath
public import TFIMCKG.ExteriorVUOriginalDisorderedNumber
public import TFIMCKG.EntropyFlowNativeMLSIEndpoint

/-! Original Gaussian CKG: combine the actual V-transport entropy theorem
with comparison to the original U-transport number, then use native
Gaussian entropy production. External priors are named BG/DSS static
inputs and the standard CDL C.3 and normalized product Gross estimates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

set_option maxHeartbeats 1150000 in
theorem exterior_original_disordered_square_root_entropy_cubic
    (K g C ξ c Cp : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hc : 0≤c) (hCp : 0≤Cp)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS)
    (hCDL : EntropyFlowCDLSinglePairBound c) (hProd : EntropyFlowProductGrossBound Cp) :
    ∃ D : ℝ,0<D ∧ ∀ (L : ℕ) (b : Boundary) (s : ℝ),s∈Icc (0:ℝ) 1 →
      let Q := hamiltonian L b (disorderedManuscriptK K s) (disorderedManuscriptG g s)
      let hQ := hamiltonian_isHermitian L b (disorderedManuscriptK K s) (disorderedManuscriptG g s)
      ∀Y : SpinCutMatrix (Site L),Y.IsHermitian → ‖gaussianVectorizeEquiv _ Y‖=1 →
        squaredTransportEntropy Y (gibbsSqrt Q hQ)≤D*gaussianParentForm Q (pauliProposals L) Y := by
  obtain ⟨A,CV,hA,hCV,hEntropy⟩ :=
    exterior_regional_manuscript_entropy_path hK hg hC hξ hc hCp hBG hDSS hCDL hProd
  obtain ⟨M,hM,hEnergy⟩ :=
    exterior_vu_original_disordered_number K g C ξ CV hK hg hC hξ hCV hBG hDSS
  let D := 1+A*M
  have hD : 0<D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro L b s hs Q hQ Y hY hYn
  obtain ⟨V,_,hVL,hV⟩ := hEntropy L b
  obtain ⟨hV₁,hV₂,hVΩ,hEnt⟩ := hV s hs
  have hUnit : star (V s)*V s=1 ∧ V s*star (V s)=1 := ⟨hV₁,hV₂⟩
  have hNum := hEnergy L b V hVL s hs hUnit hVΩ Y
  rw [exterior_vu_product_number_excitation_frame] at hNum
  have hNamed : (∑i : Site L,‖exteriorTiltVacuumComplement i (star (V s) (gaussianVectorizeEquiv _ Y))‖^2)≤
      M*gaussianParentForm Q (pauliProposals L) Y := hNum
  exact (hEnt Y hY hYn).trans (le_trans
    ((mul_le_mul_of_nonneg_left hNamed hA).trans_eq (by ring))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (gaussianParentForm_nonneg Q _ Y)))

theorem exterior_original_disordered_MLSI_cubic
    (K g C ξ c Cp : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hc : 0≤c) (hCp : 0≤Cp)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS)
    (hCDL : EntropyFlowCDLSinglePairBound c) (hProd : EntropyFlowProductGrossBound Cp) :
    ∃ a : ℝ,0<a ∧ ∀ (L : ℕ) (b : Boundary) (s : ℝ),s∈Icc (0:ℝ) 1 →
      let Q := hamiltonian L b (disorderedManuscriptK K s) (disorderedManuscriptG g s)
      let hQ := hamiltonian_isHermitian L b (disorderedManuscriptK K s) (disorderedManuscriptG g s)
      ∀ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        a*umegakiEntropy ρ (gibbsDensity Q hQ)≤gaussianEntropyProduction hQ (pauliProposals L) ρ := by
  obtain ⟨D,hD,h⟩ := exterior_original_disordered_square_root_entropy_cubic
    K g C ξ c Cp hK hg hC hξ hc hCp hBG hDSS hCDL hProd
  refine ⟨D⁻¹,inv_pos.mpr hD,?_⟩
  intro L b s hs Q hQ
  exact entropyFlow_native_MLSI_from_parent hQ (pauliProposals L) (pauliProposals_isHermitian L)
    D hD (h L b s hs)

theorem exterior_original_disordered_MLSI
    (K g C ξ c Cp : ℝ) (hK : 0≤K) (hg : 0<g) (hC : 0<C) (hξ : 0<ξ)
    (hc : 0≤c) (hCp : 0≤Cp)
    (hBG : DisorderedFreeSquareBG K g C ξ) (hDSS : DisorderedFiniteDSS)
    (hCDL : EntropyFlowCDLSinglePairBound c) (hProd : EntropyFlowProductGrossBound Cp) :
    ∃ a : ℝ,0<a ∧ ∀ (L : ℕ) (b : Boundary),
      let Q := hamiltonian L b K g
      let hQ := hamiltonian_isHermitian L b K g
      ∀ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        a*umegakiEntropy ρ (gibbsDensity Q hQ)≤gaussianEntropyProduction hQ (pauliProposals L) ρ := by
  obtain ⟨a,ha,h⟩ := exterior_original_disordered_MLSI_cubic K g C ξ c Cp hK hg hC hξ hc hCp hBG hDSS hCDL hProd
  refine ⟨a,ha,?_⟩
  intro L b
  let F (k g : ℝ) : Prop :=
    let Q := hamiltonian L b k g
    let hQ := hamiltonian_isHermitian L b k g
    ∀ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
      a*umegakiEntropy ρ (gibbsDensity Q hQ)≤gaussianEntropyProduction hQ (pauliProposals L) ρ
  change F K g
  have hK₁ : disorderedManuscriptK K 1=K := by
    norm_num [disorderedManuscriptK,disorderedCubicPositive,disorderedCubic]
  have hg₁ : disorderedManuscriptG g 1=g := by
    norm_num [disorderedManuscriptG,disorderedCubicPositive,disorderedCubic]
  have h1 : F (disorderedManuscriptK K 1) (disorderedManuscriptG g 1) := h L b 1 (by norm_num)
  rwa [hK₁,hg₁] at h1

end TFIMCKG
