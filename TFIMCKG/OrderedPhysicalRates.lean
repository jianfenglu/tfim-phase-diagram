module

public import TFIMCKG.EntropyGapUpper
public import TFIMCKG.OrderedPhysicalSlowdown

/-! # Simultaneous ordered-phase bounds for the actual CKG dynamics
The same finite-volume Born witness yields an exponentially small KMS gap,
an exponentially small upper bound on every all-state faithful MLSI rate,
and an exponentially large worst-case quarter-trace mixing time. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix ComplexOrder

/-- Source §§4.1–4.2 as a single implication. Only the static ordered-phase
input of Proposition 3.1 remains in the hypotheses. The time statement is
pointwise over every time meeting the quarter-trace criterion, so it works
without introducing an arbitrary empty-set mixing-time convention. -/
theorem tfim_ordered_CKG_three_rates_of_witness (b : Boundary) (K g P a : ℝ)
    (ha : 0 < a) (hP : 0 ≤ P) (N : ℕ)
    (hStatic : ∀ L ≥ N, HasOrderedBallWitness L b K g (L/1000) (P*Real.exp (-(a*(L:ℝ))))) :
    ∃ D d : ℝ, 0 < D ∧ 0 < d ∧ ∃ N' : ℕ, ∀ L ≥ N',
      let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
      let η := D*Real.exp (-(d*(L:ℝ)))
      tfimGaussianKMSGap L b K g ≤ η ∧
      (∀ α : ℝ, (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        α*umegakiEntropy ρ σ ≤ gaussianEntropyProduction (hamiltonian_isHermitian L b K g)
          (pauliProposals L) ρ) → α ≤ 2*η) ∧
      (∀ t : ℝ, 0 ≤ t → (∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
        ρ.PosSemidef → ρ.trace = 1 → matrixTraceNorm
          (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ -
            σ.matrix) / 2 ≤ 1 / 4) → (Real.log 2 / D)*Real.exp (d*(L:ℝ)) ≤ t) := by
  obtain ⟨D,d,hD,hd,N',hG⟩ := tfim_KMSGap_exponential_of_ordered_witness b K g P a ha hP N hStatic
  refine ⟨D,d,hD,hd,max N' 1, ?_⟩
  intro L hL σ η
  have hn := (le_max_left N' 1).trans hL
  have hL0 : 0 < L := (le_max_right N' 1).trans hL
  refine ⟨hG L hn,fun α hα => (tfimGaussian_MLSI_rate_le_two_mul_KMSGap L b K g α hL0 hα).trans
    (mul_le_mul_of_nonneg_left (hG L hn) (by norm_num)),?_⟩
  intro t ht hmix
  have hgap := (tfimGaussianKMSGap_characterization L b K g hL0).1
  calc
    _ = Real.log 2 / (D*Real.exp (-(d*(L:ℝ)))) := by rw [Real.exp_neg]; field_simp
    _ ≤ Real.log 2 / tfimGaussianKMSGap L b K g :=
      div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hgap (hG L hn)
    _ ≤ t := tfimGaussianStateEvolution_log_two_div_gap_le_of_half_trace_le_quarter
      L b K g t hL0 ht hmix
end TFIMCKG
