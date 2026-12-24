module

public import TFIMCKG.NewResults.Assembly.Exponential
public import TFIMCKG.NewResults.Assembly.Positive

/-! Appendix L.4 after the whole-system estimate (L.14).
The input is a bound for positive unit matrices, uniform in the side
length and boundary. The conclusion includes all states and all times
past the mixing threshold. -/

public section

open scoped Matrix ComplexOrder

namespace TFIMCKG

private theorem invert_power_bound {d s x : ℝ} (hd : 0 ≤ d) (hs : 0 < s)
    (h : 1 ≤ 4 * (Real.exp x * d^s)) :
    (4 : ℝ)⁻¹ ^ (s⁻¹) * Real.exp (-x * s⁻¹) ≤ d := by
  have h' : (4 : ℝ)⁻¹ * Real.exp (-x) ≤ d^s := by
    rw [Real.exp_neg, ← mul_inv, inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith only [h]
  have hp := Real.rpow_le_rpow (by positivity) h' (inv_pos.mpr hs).le
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv hd hs.ne',
    ← Real.exp_mul] at hp
  exact hp

theorem tfim_whole_distance_to_rates_of_inputs (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g)
    (hwhole : ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ 2*s ≤ 1 ∧ ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      ∀ Y : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
        Y.PosSemidef → ‖gaussianVectorizeEquiv _ Y‖ = 1 →
        ∃ z : ℂ, ‖gaussianVectorizeEquiv _ Y - z • tfimGaussianGibbsVector L b K g‖ ≤
          Real.exp (C * ((L : ℝ) + 1)) *
            (gaussianParentForm (hamiltonian L b K g) (pauliProposals L) Y)^s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      Real.exp (-C * ((L : ℝ) + 1)) ≤ tfimGaussianKMSGap L b K g ∧
      (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        Real.exp (-C * ((L : ℝ) + 1)) *
          umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
            gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℝ,
        Real.exp (C * ((L : ℝ) + 1)) * (1 + Real.log ε⁻¹) ≤ t →
        ∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
          ρ.PosSemidef → ρ.trace = 1 →
            matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
              (pauliProposals L) t ρ -
                (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix) / 2 ≤ ε :=
    by
  apply tfim_exponential_rates_of_inputs K g hK hg
  obtain ⟨C, s, hC, hs, hs', hy⟩ := hwhole
  refine ⟨(4 : ℝ)⁻¹ ^ (s⁻¹), C * s⁻¹, by positivity, by positivity, ?_⟩
  intro L b hadm
  have hL : 0 < L := by rcases hadm with h | h <;> omega
  have h := tfim_gap_from_positive_distance L b K g hL hs hs'
    (Real.exp_pos _).le (hy L b hadm)
  have hd := (tfimGaussianKMSGap_characterization L b K g hL).1
  rw [show -(C * s⁻¹) * ((L : ℝ) + 1) = -(C * ((L : ℝ) + 1)) * s⁻¹ by ring]
  exact invert_power_bound hd.le hs h

end TFIMCKG
