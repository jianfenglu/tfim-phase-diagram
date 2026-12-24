module

public import TFIMCKG.GaussianExactGap
public import TFIMCKG.EntropyProduction
public import TFIMCKG.FieldCutPhaseBoundary
public import TFIMCKG.DisorderedBGPoissonSusceptibility
public import TFIMCKG.DisorderedDSSSimpleGraph
public import TFIMCKG.NewResults.Frozen.RodHeatBathGap
import TFIMCKG.NewResults.Slab.Strict
import TFIMCKG.NewResults.Slab.Uniform
import TFIMCKG.FieldCutThermalCriticalRates

/-! Theorem 6.14. The time-circle response estimate is finite and
unconditional. The subcritical donor uses BG and the signed, pinned
comparison uses finite DSS. -/

public section

open scoped Matrix ComplexOrder

namespace TFIMCKG

theorem tfim_critical_rod_comparison_from_BG_and_DSS_proof
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow (min 1 (rodHeatBathGap L b K g
        (by rcases hadm with h | h <;> omega) hg) / ((L : ℝ)^2 + 2)) C ≤
          tfimGaussianKMSGap L b K g :=
  tfim_rod_comparison_from_response_of_inputs hBG hDSS g hg
    (slabResponseBound (tfim_thermalCriticalCoupling_pos hg.le) hg)

end TFIMCKG
