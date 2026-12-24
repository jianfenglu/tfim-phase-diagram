module

public import TFIMCKG.GaussianExactGap
public import TFIMCKG.EntropyProduction
import TFIMCKG.NewResults.Assembly.Time

/-! Appendix L.4, p. 163, L5921. Rate conversion from the whole-system gap bound. -/

public section

open scoped Matrix ComplexOrder

namespace TFIMCKG

/-- Absorb the volume and the prefactor into an exponent uniform in the side length. -/
private theorem volume_le_gap_mul_exp {x u A : ℝ} (B : ℝ)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hA : 0 < A) :
    2 * (2 + x^2 * u) ≤ A * Real.exp (-B * (x + 1)) *
      Real.exp ((B + 2 + |Real.log (2 * (2 + u) / A)|) * (x + 1)) := by
  have hsq : x^2 ≤ Real.exp (2 * (x + 1)) := by
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ hx (by linarith only [Real.add_one_le_exp (x + 1)]) _
  have h₁ : 1 ≤ Real.exp (2 * (x + 1)) := Real.one_le_exp (by positivity)
  let d := |Real.log (2 * (2 + u) / A)|
  have hd : 2 * (2 + u) ≤ A * Real.exp (d * (x + 1)) := by
    rw [← div_le_iff₀' hA, ← Real.log_le_iff_le_exp (by positivity)]
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
  calc
    _ ≤ 2 * (2 + u) * Real.exp (2 * (x + 1)) := by
      linarith only [h₁, mul_le_mul_of_nonneg_right hsq hu]
    _ ≤ A * Real.exp (d * (x + 1)) * Real.exp (2 * (x + 1)) :=
      mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc A, mul_assoc A, ← Real.exp_add, ← Real.exp_add]
      unfold d
      ring_nf

/-- Corollary 2.12 (p. 15, L0620), conditional on the gap estimate of Appendix L.4. -/
theorem tfim_exponential_rates_of_inputs (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (hgap : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
        A * Real.exp (-B * ((L : ℝ) + 1)) ≤ tfimGaussianKMSGap L b K g) :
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
                (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix) / 2 ≤ ε := by
  obtain ⟨A, B, hA, hB, hbound⟩ := hgap
  let u := Real.log 2 + 4*K + 2*g
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : 0 ≤ u := by unfold u; positivity
  let C := B + 2 + |Real.log (2 * (2 + u) / A)|
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro L b hadm
  have hL : 0 < L := by rcases hadm with h | h <;> omega
  let D := 2 * (2 + (L : ℝ)^2 * u)
  have hvol : 0 ≤ (L : ℝ)^2 * u := mul_nonneg (sq_nonneg _) hu
  have hD : 1 ≤ D := by unfold D; linarith only [hvol]
  have hscale : D ≤ tfimGaussianKMSGap L b K g * Real.exp (C * ((L : ℝ) + 1)) :=
    (volume_le_gap_mul_exp B (Nat.cast_nonneg L) hu hA).trans
      (mul_le_mul_of_nonneg_right (hbound L b hadm) (Real.exp_pos _).le)
  have hr : Real.exp (-C * ((L : ℝ) + 1)) * D ≤ tfimGaussianKMSGap L b K g := by
    rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
    exact hscale
  have hGap := (le_mul_of_one_le_right (Real.exp_pos _).le hD).trans hr
  refine ⟨hGap, tfim_production_of_rate_le L b K g _ hK hg.le hL hr, ?_⟩
  intro ε hε hε' t ht
  have hεlog := Real.log_nonneg ((one_le_inv₀ hε).mpr hε'.le)
  have ht₀ : 0 ≤ t :=
    (show 0 ≤ Real.exp (C * ((L : ℝ) + 1)) * (1 + Real.log ε⁻¹) by positivity).trans ht
  apply tfim_trace_distance_of_clock L b K g ε t hK hg.le hL hε ht₀
  have hsmall : Real.log (1 / (2*ε)) ≤ Real.log ε⁻¹ := by
    rw [← one_div ε]
    exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le hε (by linarith))
  calc
    _ ≤ D * (1 + Real.log ε⁻¹) := by
      rw [mul_add D, mul_one]
      apply add_le_add
      · change (L : ℝ)^2 / 2 * u ≤ D
        unfold D
        linarith only [hvol]
      · exact hsmall.trans (le_mul_of_one_le_left hεlog hD)
    _ ≤ tfimGaussianKMSGap L b K g * Real.exp (C * ((L : ℝ) + 1)) * (1 + Real.log ε⁻¹) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ht ((Real.exp_pos _).le.trans hGap)

end TFIMCKG
