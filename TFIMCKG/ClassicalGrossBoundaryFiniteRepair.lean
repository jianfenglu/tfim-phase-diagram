module
public import TFIMCKG.ClassicalGrossBoundaryEndpoint
public import TFIMCKG.ClassicalFiniteHeatBathPositive

/-! The literature need only cover even tori of side at least four. The
size-two simple graph gets its own native, kernel-checked heat-bath rate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

theorem tfim_zero_field_original_MLSI_from_large_boundary_Gross (K cF cP : ℝ)
    (hcF : 0<cF) (hcP : 0<cP)
    (hF : ∀ L : ℕ,0<L → HasClassicalGrossForRates (L:=L) .free K cF (fun _ _=>1))
    (hP : ∀ L : ℕ,4≤L → Even L →
      HasClassicalGrossForRates (L:=L) .periodic K cP (classicalHBRate .periodic K)) :
    ∃ a : ℝ,0<a ∧ ∀ (L : ℕ) (b : Boundary), zeroFieldClassicalManuscriptVolumes L b →
      ∀ ρ : FaithfulDensityMatrix (ClassicalConfiguration L),
        let Q := hamiltonian L b K 0
        let hQ := hamiltonian_isHermitian L b K 0
        a*umegakiEntropy ρ (gibbsDensity Q hQ)≤gaussianEntropyProduction hQ (pauliProposals L) ρ := by
  obtain ⟨c,hc,h⟩ := tfim_zero_field_heatBath_MLSI_lower K
  obtain ⟨a₂,ha₂,h₂⟩ := classical_finite_heatBath_positive_MLSI 2 .periodic K
  let aF := 4*(classicalHeatBathRateFloor K*cF)
  let aP := 4*cP
  let a := min (min (c*aF) (c*aP)) (c*a₂)
  let z := 2*classicalSingleFlipRate 0
  have hF₀ : 0<aF := mul_pos (by norm_num) (mul_pos (classicalHeatBathRateFloor_pos K) hcF)
  have hP₀ : 0<aP := mul_pos (by norm_num) hcP
  have ha : 0<a := lt_min (lt_min (mul_pos hc hF₀) (mul_pos hc hP₀)) (mul_pos hc ha₂)
  have hz : 0<z := mul_pos (by norm_num) (classicalSingleFlipRate_pos 0)
  refine ⟨min a z,lt_min ha hz,?_⟩
  intro L b hb ρ
  have he := umegakiEntropy_nonneg ρ
    (gibbsDensity (hamiltonian L b K 0) (hamiltonian_isHermitian L b K 0))
  have hStep (v : ℝ) (hv : a≤c*v) (hvH : HasClassicalHeatBathMLSI (L:=L) b K v) :
      min a z * umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K 0))≤
        gaussianEntropyProduction (hamiltonian_isHermitian L b K 0) (pauliProposals L) ρ :=
    (mul_le_mul_of_nonneg_right (min_le_min hv le_rfl) he).trans (h L b v hvH ρ)
  cases b with
  | free =>
    exact hStep aF ((min_le_left ..).trans (min_le_left ..))
      (classical_heatBath_MLSI_from_unit_rate_Gross .free K cF (hF L hb))
  | periodic =>
    change 0<L ∧ Even L at hb
    by_cases hlarge : 4≤L
    · exact hStep aP ((min_le_left ..).trans (min_le_right ..))
        (classical_heatBath_MLSI_from_Gross .periodic K cP (hP L hlarge hb.2))
    · have hsmall : L=2 := by
        obtain ⟨m,hm⟩ := hb.2
        omega
      subst L
      exact hStep a₂ (min_le_right ..) h₂

theorem tfim_zero_field_original_closed_decay_from_large_boundary_Gross (K cF cP : ℝ)
    (hcF : 0<cF) (hcP : 0<cP)
    (hF : ∀ L : ℕ,0<L → HasClassicalGrossForRates (L:=L) .free K cF (fun _ _=>1))
    (hP : ∀ L : ℕ,4≤L → Even L →
      HasClassicalGrossForRates (L:=L) .periodic K cP (classicalHBRate .periodic K)) :
    ∃ a : ℝ,0<a ∧ ∀ (L : ℕ) (b : Boundary), zeroFieldClassicalManuscriptVolumes L b →
      let Q := hamiltonian L b K 0
      let hQ := hamiltonian_isHermitian L b K 0
      let σ := gibbsDensity Q hQ
      ∀ (ρ : SpinCutMatrix (Site L)),ρ.PosSemidef → ρ.trace=1 → ∀ t≥0,
        exteriorEntropyClosed (gaussianStateEvolution hQ (pauliProposals L) t ρ) σ≤
          Real.exp (-a*t)*exteriorEntropyClosed ρ σ := by
  obtain ⟨a,ha,hMLSI⟩ :=
    tfim_zero_field_original_MLSI_from_large_boundary_Gross K cF cP hcF hcP hF hP
  refine ⟨a,ha,?_⟩
  intro L b hb Q hQ σ ρ hρ htr t ht
  exact gaussian_closedEntropy_exp_decay_of_faithful_MLSI hQ (pauliProposals L)
    (pauliProposals_isHermitian L) a (hMLSI L b hb) ρ hρ htr ht

end TFIMCKG
