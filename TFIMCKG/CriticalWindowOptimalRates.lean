module
public import TFIMCKG.GaussianOrdinaryRate
public import TFIMCKG.CriticalWindowEnvelope
/-! Optimal-rate versions of the classical-intercept comparison and of
the neighboring disordered-side infimum: the suprema below are attained
and nonnegative, not formal names for a chosen admissible lower bound. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set
open scoped Matrix ComplexOrder

def classicalHeatBathOptimalMLSI (L : ℕ) (b : Boundary) (K : ℝ) : ℝ :=
  sSup {α : ℝ | HasClassicalHeatBathMLSI (L:=L) b K α}

theorem classicalHeatBathOptimalMLSI_characterization (L : ℕ) (b : Boundary) (K : ℝ) (hL : 0<L) :
    IsGreatest {α : ℝ | HasClassicalHeatBathMLSI (L:=L) b K α} (classicalHeatBathOptimalMLSI L b K) ∧
      0≤classicalHeatBathOptimalMLSI L b K := by
  let A:={α:ℝ | HasClassicalHeatBathMLSI (L:=L) b K α}
  obtain ⟨_,_,C,_,hcmp⟩:=tfim_zero_field_MLSI_rate_equivalence K
  have hzero : (0:ℝ)∈tfimAdmissibleOrdinaryRates L b K 0 := by
    intro ρ
    simpa only [zero_mul] using gaussianEntropyProduction_nonneg
      (hamiltonian_isHermitian L b K 0) (pauliProposals L) (pauliProposals_isHermitian L) ρ
  have hz : 0∈A := by change HasClassicalHeatBathMLSI (L:=L) b K (0:ℝ);simpa using (hcmp L b 0 hL le_rfl).2 hzero
  obtain ⟨B,_,hB⟩:=classical_heatBath_MLSI_rate_bounded
  have hb : BddAbove A := ⟨B,fun a ha=>hB L b K a hL ha⟩
  have hsup : 0≤sSup A := le_csSup hb hz
  have hmem : sSup A∈A := by
    intro f hf hn
    let D:=classicalRelativeEntropy (classicalGibbsProb b K) f
    by_cases hD:0<D
    · apply (le_div_iff₀ hD).mp
      exact csSup_le ⟨0,hz⟩ (fun a ha=>(le_div_iff₀ hD).mpr (ha f hf hn))
    · exact (mul_nonpos_of_nonneg_of_nonpos hsup (le_of_not_gt hD)).trans (by simpa only [zero_mul] using hz f hf hn)
  exact ⟨⟨hmem,fun _ hy=>le_csSup hb hy⟩,hsup⟩

theorem tfim_zero_field_optimal_MLSI_rates_comparable (K : ℝ) :
    ∃ c>(0:ℝ),∃ C>(0:ℝ),∀ L:ℕ,∀ b:Boundary,0<L→
    c*classicalHeatBathOptimalMLSI L b K≤tfimGaussianOrdinaryMLSI L b K 0 ∧
    tfimGaussianOrdinaryMLSI L b K 0≤C*classicalHeatBathOptimalMLSI L b K := by
  obtain ⟨c,hc,C,hC,h⟩:=tfim_zero_field_MLSI_rate_equivalence K
  refine ⟨c,hc,C,hC,?_⟩
  intro L b hL
  obtain ⟨hQ,hQ0⟩:=tfimGaussianOrdinaryMLSI_characterization L b K 0 hL
  obtain ⟨hHB,hHB0⟩:=classicalHeatBathOptimalMLSI_characterization L b K hL
  have hlo := (h L b _ hL hHB0).1 hHB.1
  have hhi := hHB.2 ((h L b _ hL hQ0).2 hQ.1)
  exact ⟨hQ.2 hlo,(div_le_iff₀ hC).mp hhi |>.trans_eq (mul_comm ..)⟩

/-- Both literal infima, for optimal rates and arbitrarily large positive
even volume families separately. -/
theorem tfim_disordered_infimum_optimal_rates {J g c s : ℝ}
    (hJ : 0<J) (hg : 0≤g) (hc : 0<c) (hs : 0<s)
    (hcrit : ∀ᶠ L : ℕ in atTop,∀ b : Boundary,∃ x y : Site L,
      c*(L:ℝ)≤((tfimCutGraph L b).dist y x:ℝ) ∧ s/(L:ℝ)≤|criticalBornCorrelation L b J g x y|) :
    ∃ D>(0:ℝ),∀ N:ℕ,∃ δ₀>(0:ℝ),∀ δ:ℝ,0<δ→δ≤δ₀→∀ b : Boundary,
      let η:=D*δ*Real.log (1/δ)^5
      sInf {a:ℝ | ∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧ a=tfimGaussianKMSGap L b (J-δ) g} ≤ η ∧
      sInf {a:ℝ | ∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧ a=tfimGaussianOrdinaryMLSI L b (J-δ) g} ≤ 2*η := by
  obtain ⟨D,hD,henv⟩:=tfim_disordered_even_size_rate_envelope hJ hg hc hs hcrit
  refine ⟨D,hD,?_⟩;intro N
  obtain ⟨δ₀,hδ₀,he⟩:=henv N
  refine ⟨δ₀,hδ₀,?_⟩;intro δ hδ hδ' b η
  obtain ⟨L,hn,hl,hev,hb⟩:=he δ hδ hδ'
  obtain ⟨hq,hm⟩:=hb b
  let A:={a:ℝ|∃ l:ℕ,N≤l ∧ 0<l ∧ Even l ∧ a=tfimGaussianKMSGap l b (J-δ) g}
  let B:={a:ℝ|∃ l:ℕ,N≤l ∧ 0<l ∧ Even l ∧ a=tfimGaussianOrdinaryMLSI l b (J-δ) g}
  have ha : BddBelow A := ⟨0,by
    rintro _ ⟨l,_,h,_,rfl⟩
    exact (tfimGaussianKMSGap_characterization l b _ g h).1.le⟩
  have hbb : BddBelow B := ⟨0,by
    rintro _ ⟨l,_,h,_,rfl⟩
    exact (tfimGaussianOrdinaryMLSI_characterization l b _ g h).2⟩
  have hopt := (tfimGaussianOrdinaryMLSI_characterization L b (J-δ) g hl).1.1
  exact ⟨(csInf_le ha (show tfimGaussianKMSGap L b (J-δ) g∈A from ⟨L,hn,hl,hev,rfl⟩)).trans hq,
    (csInf_le hbb (show tfimGaussianOrdinaryMLSI L b (J-δ) g∈B from ⟨L,hn,hl,hev,rfl⟩)).trans (hm _ hopt)⟩
end TFIMCKG

