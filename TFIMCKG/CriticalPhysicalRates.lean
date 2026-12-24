module
public import TFIMCKG.CriticalLogSix
public import TFIMCKG.OrderedPhysicalRates
/-! Critical part of the manuscript's spectral conversions. The static hypothesis
is the exact finite Gibbs longitudinal correlation; upper bounds on the actual
gap and every ordinary MLSI rate give a lower bound on quarter-trace mixing. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix ComplexOrder
theorem tfim_critical_three_rates_of_born_signal (K g c0 s0 : ℝ) (hc0 : 0<c0) (hs0 : 0<s0) :
    ∃ A : ℝ, 0<A ∧ ∀ (L : ℕ) (b : Boundary) (x y : Site L),
      c0*L ≤ ((tfimCutGraph L b).dist y x:ℝ) →
      s0/L ≤ |criticalBornCorrelation L b K g x y| →
      let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
      let η := A*Real.log ((L:ℝ)+2)^6/(L:ℝ)^2
      tfimGaussianKMSGap L b K g≤η ∧
      (∀ α : ℝ, (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        α*umegakiEntropy ρ σ ≤ gaussianEntropyProduction (hamiltonian_isHermitian L b K g)
          (pauliProposals L) ρ) → α≤2*η) ∧
      (∀ t : ℝ, 0≤t → (∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
        ρ.PosSemidef → ρ.trace=1 → matrixTraceNorm
          (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ-σ.matrix)/2≤1/4) →
        Real.log 2 / η≤t) := by
  obtain ⟨A,hA,hbound⟩ := tfim_critical_gap_logSix_of_born_signal K g c0 s0 hc0 hs0
  refine ⟨A,hA,?_⟩
  intro L b x y hd hs σ η
  have hL : 0<L := by by_contra! hn; have := x.1.isLt; omega
  have hg := hbound L b x y hd hs
  refine ⟨hg,fun α hα => (tfimGaussian_MLSI_rate_le_two_mul_KMSGap L b K g α hL hα).trans
    (mul_le_mul_of_nonneg_left hg (by norm_num)),?_⟩
  intro t ht hmix
  have hgap := (tfimGaussianKMSGap_characterization L b K g hL).1
  exact (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) hgap hg).trans
    (tfimGaussianStateEvolution_log_two_div_gap_le_of_half_trace_le_quarter L b K g t hL ht hmix)
end TFIMCKG
