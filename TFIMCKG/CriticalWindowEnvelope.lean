module
public import TFIMCKG.CriticalWindowRates
public import TFIMCKG.CriticalWindowEvenScale
public import TFIMCKG.CriticalSquareSeparation
/-! Finite-size implications for the disordered-side approach to criticality.
At each small deficit a demonstrable even size, valid for both boundaries,
witnesses the rate upper bounds. This is not a large-volume limit at fixed
positive deficit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Matrix ComplexOrder

/-- A single even spatial side witnesses the gap and all ordinary MLSI rate
upper bounds for both boundary conditions. The side can be required to
exceed any specified threshold without changing the prefactor. -/
theorem tfim_disordered_even_size_rate_envelope {J g c s : ℝ}
    (hJ : 0<J) (hg : 0≤g) (hc : 0<c) (hs : 0<s)
    (hcrit : ∀ᶠ L : ℕ in atTop,∀ b : Boundary,∃ x y : Site L,
      c*(L:ℝ)≤((tfimCutGraph L b).dist y x:ℝ) ∧ s/(L:ℝ)≤|criticalBornCorrelation L b J g x y|) :
    ∃ D>(0:ℝ),∀ N:ℕ,∃ δ₀>(0:ℝ),∀ δ:ℝ,0<δ→δ≤δ₀→∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧
      ∀ b : Boundary, let η:=D*δ*Real.log (1/δ)^5
      tfimGaussianKMSGap L b (J-δ) g≤η ∧
      (∀ α:ℝ,(∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        α*umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b (J-δ) g))≤
        gaussianEntropyProduction (hamiltonian_isHermitian L b (J-δ) g) (pauliProposals L) ρ)→α≤2*η) := by
  obtain ⟨A,hA,h⟩:=tfim_disordered_window_rates_of_critical_signal (w:=32) hJ hg (by norm_num) hc hs hcrit
  refine ⟨64*A,by positivity,?_⟩;intro N
  obtain ⟨δ₀,h₀,he⟩:=criticalWindow_even_scale N
  refine ⟨min δ₀ J,lt_min h₀ hJ,?_⟩
  intro δ hδ hδ'
  obtain ⟨L,hn,hl,heven,hwin,hscale⟩:=he δ hδ (hδ'.trans (min_le_left _ _))
  have hPJ : 0≤J-δ := sub_nonneg.mpr (hδ'.trans (min_le_right _ _))
  refine ⟨L,hn,hl,heven,?_⟩
  intro b η
  have hraw:=h L b hl (J-δ) hPJ (by linarith) (by simpa only [sub_sub_cancel] using hwin)
  have hfee : A*Real.log ((L:ℝ)+2)^6/(L:ℝ)^2≤η := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hscale hA.le).trans_eq (by dsimp [η]; ring)
  exact ⟨hraw.1.trans hfee, fun α hα => (hraw.2 α hα).trans (by linarith only [hfee])⟩

/-- Literal infimum of the optimal finite-volume gap over positive even
sizes, with fixed boundary: no interchange of limits, and arbitrarily
large lower size cutoff N is allowed. -/
theorem tfim_disordered_infimum_gap {J g c s : ℝ}
    (hJ : 0<J) (hg : 0≤g) (hc : 0<c) (hs : 0<s)
    (hcrit : ∀ᶠ L : ℕ in atTop,∀ b : Boundary,∃ x y : Site L,
      c*(L:ℝ)≤((tfimCutGraph L b).dist y x:ℝ) ∧ s/(L:ℝ)≤|criticalBornCorrelation L b J g x y|) :
    ∃ D>(0:ℝ),∀ N:ℕ,∃ δ₀>(0:ℝ),∀ δ:ℝ,0<δ→δ≤δ₀→∀ b : Boundary,
      sInf {a:ℝ | ∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧ a=tfimGaussianKMSGap L b (J-δ) g} ≤ D*δ*Real.log (1/δ)^5 := by
  obtain ⟨D,hD,henv⟩:=tfim_disordered_even_size_rate_envelope hJ hg hc hs hcrit
  refine ⟨D,hD,?_⟩;intro N
  obtain ⟨δ₀,hδ₀,he⟩:=henv N
  refine ⟨δ₀,hδ₀,?_⟩;intro δ hδ hδ' b
  obtain ⟨L,hn,hl,hev,hb⟩:=he δ hδ hδ'
  refine (csInf_le ?_ (show tfimGaussianKMSGap L b (J-δ) g∈{a:ℝ | ∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧ a=tfimGaussianKMSGap L b (J-δ) g} from ⟨L,hn,hl,hev,rfl⟩)).trans (hb b).1
  refine ⟨0,?_⟩
  rintro _ ⟨L',_,hl',_,rfl⟩
  exact (tfimGaussianKMSGap_characterization L' b (J-δ) g hl').1.le

/-- Positive-field input adapter: only the actual free-box critical shell
signal is needed; the comparison to all finite boxes and tori is proved. -/
theorem tfim_disordered_even_size_of_critical_shell {J g s : ℝ}
    (hJ : 0<J) (hg : 0<g) (hs : 0<s)
    (hshell : ∀ r:ℕ,2≤r→∃ y : Site (2*r+1),criticalBoxBoundary r y ∧
      s/((r:ℝ)+1)≤criticalBornCorrelation (2*r+1) .free J g (criticalBoxCenter r) y) :
    ∃ D>(0:ℝ),∀ N:ℕ,∃ δ₀>(0:ℝ),∀ δ:ℝ,0<δ→δ≤δ₀→∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧
      ∀ b : Boundary, let η:=D*δ*Real.log (1/δ)^5
      tfimGaussianKMSGap L b (J-δ) g≤η ∧
      (∀ α:ℝ,(∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        α*umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b (J-δ) g))≤
        gaussianEntropyProduction (hamiltonian_isHermitian L b (J-δ) g) (pauliProposals L) ρ)→α≤2*η) := by
  apply tfim_disordered_even_size_rate_envelope (c:=1/8) hJ hg.le (by norm_num) hs
  filter_upwards [eventually_ge_atTop (8:ℕ)] with L hL
  exact criticalSpanningSignal_of_square_shell J g s hJ.le hg hs hshell L hL
end TFIMCKG

