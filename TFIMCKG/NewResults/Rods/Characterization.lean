module

public import TFIMCKG.NewResults.Frozen.RodHeatBathGap

/-! Optimal Poincaré constant for the rate-one per site rod heat bath. -/
public section

namespace TFIMCKG

open MeasureTheory ProbabilityTheory

theorem rodHeatBathGap_characterization (L : ℕ) (b : Boundary) (K g : ℝ)
    (hL : 0 < L) (hg : 0 < g) :
    let μ := rodMeasure L b K ⟨g, hg.le⟩
    let γ := rodHeatBathGap L b K g hL hg
    IsProbabilityMeasure μ ∧ (rodRayleighSet μ).Nonempty ∧
    0 ≤ γ ∧ γ ≤ 1 ∧
    IsGreatest {c : ℝ | ∀ f : OrderedUnitRodArray (Site L) → ℝ,
      Measurable f → (∃ B : ℝ, ∀ ω, |f ω| ≤ B) →
      c * variance f μ ≤ rodDirichlet μ f} γ := by
  have hrate : g.toNNReal = ⟨g, hg.le⟩ := NNReal.eq (Real.coe_toNNReal _ hg.le)
  have h := rodHeatBath_sInf_characterization L b K g hL hg
  rw [hrate] at h
  exact h

end TFIMCKG
