module
public import TFIMCKG.CriticalSquareSeparation

/-! Critical dynamical rates from the static inverse-radius free-shell supplier. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix ComplexOrder

theorem tfim_critical_three_rates_of_free_shell (K g c : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (hc : 0 < c)
    (hs : ∀ r : ℕ, 2 ≤ r → ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
      c / ((r:ℝ)+1) ≤ criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) y) :
    ∃ A : ℝ, 0<A ∧ ∀ (L : ℕ) (b : Boundary), 8 ≤ L →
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
  obtain ⟨A,hA,hR⟩ := tfim_critical_three_rates_of_born_signal K g (1/8) c (by norm_num) hc
  refine ⟨A,hA,?_⟩
  intro L b hL
  obtain ⟨x,y,hd,hpair⟩ := criticalSpanningSignal_of_square_shell K g c hK hg hc hs L hL b
  exact hR L b x y hd hpair

end TFIMCKG
