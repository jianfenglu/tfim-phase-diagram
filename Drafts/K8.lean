module

public import TFIMCKG.NewResults.Providers.K8

public section

open scoped Matrix ComplexOrder

namespace TFIMCKG

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem rod_critical_polynomial_gap_from_BG_and_DSS
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact TFIMCKG.rod_critical_polynomial_gap_from_BG_and_DSS_proof hBG hDSS g hg
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end TFIMCKG
-- FROZEN_ANCHOR_SUFFIX_END
