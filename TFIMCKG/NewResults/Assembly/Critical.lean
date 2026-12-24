module

public import TFIMCKG.GaussianExactGap
public import TFIMCKG.EntropyProduction
public import TFIMCKG.FieldCutPhaseBoundary
public import TFIMCKG.DisorderedBGPoissonSusceptibility
public import TFIMCKG.DisorderedDSSSimpleGraph
public import TFIMCKG.NewResults.Frozen.RodHeatBathGap
import TFIMCKG.NewResults.Assembly.Time

/-! Appendix L.5. The two comparison results are explicit inputs. -/

public section

open scoped Matrix ComplexOrder

namespace TFIMCKG

theorem tfimThermalCriticalCoupling_nonneg (g : ℝ) : 0 ≤ tfimThermalCriticalCoupling g := by
  rcases (thermalOrderedSet g).eq_empty_or_nonempty with h | h
  · simp [tfimThermalCriticalCoupling, h]
  · exact le_csInf h fun _ hv => hv.1

private theorem combine_rates {x a A b B r d : ℝ}
    (hx : 0 ≤ x) (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hB : 0 < B)
    (hr : a * (x + 2) ^ (-A) ≤ r)
    (hd : b * (min 1 r / (x^2 + 2)) ^ B ≤ d) :
    b * (min 1 a) ^ B * (x + 2) ^ (-((A + 2) * B)) ≤ d := by
  have hx1 : 1 ≤ x + 2 := by linarith
  have hx0 : 0 < x + 2 := by positivity
  have hp : 0 < (x + 2) ^ (-A) := Real.rpow_pos_of_pos hx0 _
  have hmin : 0 < min 1 a := lt_min zero_lt_one ha
  have hq : min 1 a * (x + 2) ^ (-A) ≤ min 1 r := by
    apply le_min
    · exact (mul_le_of_le_one_left hp.le (min_le_left _ _)).trans
        ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : -A ≤ 0)).trans_eq
          (Real.rpow_zero _))
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans hr
  have hdiv : min 1 a * (x + 2) ^ (-(A + 2)) ≤ min 1 r / (x^2 + 2) := by
    rw [show -(A + 2) = -A - 2 by ring, Real.rpow_sub hx0,
      Real.rpow_two, ← mul_div_assoc]
    exact div_le_div₀ ((mul_pos hmin hp).le.trans hq) hq (by positivity) (by nlinarith)
  apply le_trans _ hd
  rw [show -((A + 2) * B) = -(A + 2) * B by ring, Real.rpow_mul hx0.le, mul_assoc,
    ← Real.mul_rpow hmin.le (Real.rpow_nonneg hx0.le _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (mul_nonneg hmin.le (Real.rpow_nonneg hx0.le _)) hdiv hB.le) hb.le

private theorem polynomial_mlsi {x u c C : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hc : 0 < c) :
    c / (2 * (2 + u)) * (x + 2) ^ (-C - 2) * (2 * (2 + x^2 * u)) ≤
      c * (x + 2) ^ (-C) := by
  have h : 0 < x + 2 := by positivity
  rw [Real.rpow_sub h, Real.rpow_two]
  have hu' : 2 * (2 + x^2 * u) ≤ 2 * (2 + u) * (x + 2)^2 := by
    nlinarith [mul_nonneg hx hu]
  apply (mul_le_mul_of_nonneg_left hu' (by positivity :
    0 ≤ c / (2 * (2 + u)) * ((x + 2) ^ (-C) / (x + 2)^2))).trans
  exact le_of_eq (by field_simp)

/-- L.5, keeping both source gates in full until they are available. -/
theorem tfim_critical_polynomial_rates_of_inputs
    (hrod : ∀ (_hBG : DisorderedBGPoissonFreeSharpness) (_hDSS : DisorderedStandardFiniteDSSSingleSite)
      (g : ℝ) (hg : 0 < g),
      let K := tfimThermalCriticalCoupling g
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
        (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
        c * Real.rpow ((L : ℝ) + 2) (-C) ≤
          rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg)
    (hcomp : ∀ (_hBG : DisorderedBGPoissonFreeSharpness) (_hDSS : DisorderedStandardFiniteDSSSingleSite)
      (g : ℝ) (hg : 0 < g),
      let K := tfimThermalCriticalCoupling g
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
        (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
        c * Real.rpow (min 1 (rodHeatBathGap L b K g
          (by rcases hadm with h | h <;> omega) hg) / ((L : ℝ)^2 + 2)) C ≤
            tfimGaussianKMSGap L b K g)
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary),
      ((b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)) →
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤ tfimGaussianKMSGap L b K g ∧
      (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        c * Real.rpow ((L : ℝ) + 2) (-C - 2) *
          umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
            gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ t : ℝ,
        c⁻¹ * Real.rpow ((L : ℝ) + 2) C *
          ((L : ℝ)^2 / 2 * (Real.log 2 + 4*K + 2*g) + Real.log (1 / (2*ε))) ≤ t →
        ∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
          ρ.PosSemidef → ρ.trace = 1 →
            matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
              (pauliProposals L) t ρ -
                (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix) / 2 ≤ ε := by
  intro K
  obtain ⟨a, A, ha, hA, h₁⟩ := hrod hBG hDSS g hg
  obtain ⟨b₀, B, hb, hB, h₂⟩ := hcomp hBG hDSS g hg
  let u := Real.log 2 + 4*K + 2*g
  let D := b₀ * (min 1 a)^B
  let C := (A+2)*B
  let c := D / (2 * (2 + u))
  have hK : 0 ≤ K := tfimThermalCriticalCoupling_nonneg g
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : 0 ≤ u := by unfold u; positivity
  have hD : 0 < D := mul_pos hb (Real.rpow_pos_of_pos (lt_min zero_lt_one ha) _)
  have hc : 0 < c := by unfold c; positivity
  have hcd : c ≤ D := div_le_self hD.le (by linarith)
  refine ⟨c, C, hc, by unfold C; positivity, ?_⟩
  intro L b hadm
  have hL : 0 < L := by rcases hadm with h | h <;> omega
  have hl : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  have hx : 0 < (L : ℝ) + 2 := by positivity
  have hd : D * ((L : ℝ)+2)^(-C) ≤ tfimGaussianKMSGap L b K g :=
    combine_rates hl ha hA hb hB (h₁ L b hadm) (h₂ L b hadm)
  have hcGap : c * ((L : ℝ)+2)^(-C) ≤ tfimGaussianKMSGap L b K g :=
    (mul_le_mul_of_nonneg_right hcd (Real.rpow_nonneg hx.le _)).trans hd
  refine ⟨hcGap, tfim_production_of_rate_le L b K g _ hK hg.le hL
    ((polynomial_mlsi hl hu hD).trans hd), ?_⟩
  intro ε hε hε' t ht
  let R := (L : ℝ)^2 / 2 * u + Real.log (1 / (2 * ε))
  have hR : 0 ≤ R := by
    have : 0 ≤ Real.log (1 / (2 * ε)) := Real.log_nonneg ((one_le_div (by positivity : 0 < 2*ε)).mpr (by linarith))
    unfold R
    positivity
  change c⁻¹ * ((L : ℝ)+2)^C * R ≤ t at ht
  have ht₀ : 0 ≤ t := (show 0 ≤ c⁻¹ * ((L : ℝ)+2)^C * R by positivity).trans ht
  apply tfim_trace_distance_of_clock L b K g ε t hK hg.le hL hε ht₀
  apply le_trans _ (mul_le_mul_of_nonneg_right hcGap ht₀)
  rw [Real.rpow_neg hx.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ c * (((L : ℝ)+2)^C)⁻¹))
  change R ≤ _
  have hp : 0 < ((L : ℝ)+2)^C := Real.rpow_pos_of_pos hx _
  exact le_of_eq (by field_simp)

end TFIMCKG
