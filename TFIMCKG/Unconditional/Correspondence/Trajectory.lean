module

public import TFIMCKG.Unconditional.Correspondence.LocalUpdate
public import TFIMCKG.Unconditional.Correspondence.Normalization
public import TFIMCKG.Unconditional.Correspondence.RodL2

/-!
# The trajectory gap computed with the displayed neighbor update

The infimum over bounded tests for the explicit local update agrees with
the full L² variational formula. The new trajectory is a fresh even bridge
tilted only by its interaction with its neighbors.
-/

public section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory

/-- The same number appears in the rod-to-quantum comparison and in the
Rayleigh quotient calculated using the local conditional law. -/
theorem rodHeatBathGap_eq_neighbor (L : ℕ) (b : Boundary) (K g : ℝ)
    (hL : 0 < L) (hg : 0 < g) :
    let μ := rodMeasure L b K ⟨g, hg.le⟩
    let ν := rodMarkedMeasure L b K ⟨g, hg.le⟩
    rodHeatBathGap L b K g hL hg =
      sInf {r : ℝ | ∃ f : OrderedUnitRodArray (Site L) → ℝ,
        Measurable f ∧ (∃ B : ℝ, ∀ ω, |f ω| ≤ B) ∧ 0 < variance f μ ∧
        r = (∑ x : Site L, ∫ w, (f (orderedWorldlineRealRead (rodRightPath w)) -
          rodUpdateIntegral b K ⟨g, hg.le⟩ x (rodRightPath w) f /
            rodUpdateIntegral b K ⟨g, hg.le⟩ x (rodRightPath w) 1) ^ 2 ∂ν) /
          variance f μ} := by
  intro μ ν
  unfold rodHeatBathGap
  congr 1
  ext r
  constructor
  · rintro ⟨f,hf,⟨B,hB⟩,hv,rfl⟩
    exact ⟨f,hf,⟨B,hB⟩,hv,congrArg (· / variance f μ)
      (rodDirichlet_eq_neighbor b K ⟨g, hg.le⟩ hL hf hB)⟩
  · rintro ⟨f,hf,⟨B,hB⟩,hv,rfl⟩
    exact ⟨f,hf,⟨B,hB⟩,hv,congrArg (· / variance f μ)
      (rodDirichlet_eq_neighbor b K ⟨g, hg.le⟩ hL hf hB).symm⟩

end TFIMCKG
