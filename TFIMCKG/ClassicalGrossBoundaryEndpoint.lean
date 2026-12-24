module
public import TFIMCKG.ClassicalGrossHeatBathNormalization

/-! The free-box Gross inequality may be given in the unit-flip form
of Bauerschmidt–Dagallier (1.2)–(1.3), and the even-periodic one in
the rate-one heat-bath form of Lubetzky–Sly (2.1), Theorem 2.3.
Neither cited classical theorem is proved here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-- The actual free-square and even-periodic manuscript volume families. -/
def zeroFieldClassicalManuscriptVolumes (L : ℕ) (b : Boundary) : Prop :=
  match b with
  | .free => 0<L
  | .periodic => 0<L ∧ Even L

theorem tfim_zero_field_original_MLSI_from_boundary_Gross (K cF cP : ℝ)
    (hcF : 0<cF) (hcP : 0<cP)
    (hF : ∀ L : ℕ,0<L → HasClassicalGrossForRates (L:=L) .free K cF (fun _ _=>1))
    (hP : ∀ L : ℕ,0<L → Even L →
      HasClassicalGrossForRates (L:=L) .periodic K cP (classicalHBRate .periodic K)) :
    ∃ a : ℝ,0<a ∧ ∀ (L : ℕ) (b : Boundary), zeroFieldClassicalManuscriptVolumes L b →
      ∀ ρ : FaithfulDensityMatrix (ClassicalConfiguration L),
        let Q := hamiltonian L b K 0
        let hQ := hamiltonian_isHermitian L b K 0
        a*umegakiEntropy ρ (gibbsDensity Q hQ)≤gaussianEntropyProduction hQ (pauliProposals L) ρ := by
  obtain ⟨c,hc,h⟩ := tfim_zero_field_heatBath_MLSI_lower K
  let aF := min (c*(4*(classicalHeatBathRateFloor K*cF))) (2*classicalSingleFlipRate 0)
  let aP := min (c*(4*cP)) (2*classicalSingleFlipRate 0)
  have hm := classicalHeatBathRateFloor_pos K
  have hz := classicalSingleFlipRate_pos 0
  have hZ := mul_pos (by norm_num : 0<(2:ℝ)) hz
  have haF : 0<aF := by
    unfold aF
    exact lt_min (mul_pos hc (mul_pos (by norm_num) (mul_pos hm hcF))) hZ
  have haP : 0<aP := by
    unfold aP
    exact lt_min (mul_pos hc (mul_pos (by norm_num) hcP)) hZ
  refine ⟨min aF aP,lt_min haF haP,?_⟩
  intro L b hb ρ
  have he := umegakiEntropy_nonneg ρ
    (gibbsDensity (hamiltonian L b K 0) (hamiltonian_isHermitian L b K 0))
  cases b with
  | free =>
    exact (mul_le_mul_of_nonneg_right (min_le_left aF aP) he).trans
      (h L .free _ (classical_heatBath_MLSI_from_unit_rate_Gross .free K cF (hF L hb)) ρ)
  | periodic =>
    change 0<L ∧ Even L at hb
    exact (mul_le_mul_of_nonneg_right (min_le_right aF aP) he).trans
      (h L .periodic _ (classical_heatBath_MLSI_from_Gross .periodic K cP (hP L hb.1 hb.2)) ρ)

theorem tfim_zero_field_original_closed_decay_from_boundary_Gross (K cF cP : ℝ)
    (hcF : 0<cF) (hcP : 0<cP)
    (hF : ∀ L : ℕ,0<L → HasClassicalGrossForRates (L:=L) .free K cF (fun _ _=>1))
    (hP : ∀ L : ℕ,0<L → Even L →
      HasClassicalGrossForRates (L:=L) .periodic K cP (classicalHBRate .periodic K)) :
    ∃ a : ℝ,0<a ∧ ∀ (L : ℕ) (b : Boundary), zeroFieldClassicalManuscriptVolumes L b →
      let Q := hamiltonian L b K 0
      let hQ := hamiltonian_isHermitian L b K 0
      let σ := gibbsDensity Q hQ
      ∀ (ρ : SpinCutMatrix (Site L)),ρ.PosSemidef → ρ.trace=1 → ∀ t≥0,
        exteriorEntropyClosed (gaussianStateEvolution hQ (pauliProposals L) t ρ) σ≤
          Real.exp (-a*t)*exteriorEntropyClosed ρ σ := by
  obtain ⟨a,ha,hMLSI⟩ := tfim_zero_field_original_MLSI_from_boundary_Gross K cF cP hcF hcP hF hP
  refine ⟨a,ha,?_⟩
  intro L b hb Q hQ σ ρ hρ htr t ht
  exact gaussian_closedEntropy_exp_decay_of_faithful_MLSI hQ (pauliProposals L)
    (pauliProposals_isHermitian L) a (hMLSI L b hb) ρ hρ htr ht

end TFIMCKG
