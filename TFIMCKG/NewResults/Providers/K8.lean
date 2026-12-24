module

public import TFIMCKG.GaussianExactGap
public import TFIMCKG.EntropyProduction
public import TFIMCKG.FieldCutPhaseBoundary
public import TFIMCKG.DisorderedBGPoissonSusceptibility
public import TFIMCKG.DisorderedDSSSimpleGraph
public import TFIMCKG.NewResults.Frozen.RodHeatBathGap
import TFIMCKG.NewResults.Wire.Exit
import TFIMCKG.NewResults.Lane.Donor
import TFIMCKG.FieldCutThermalCriticalRates

/-! Proposition 6.13, rod clause. Finite box wiring and the annular donor give
the local welding estimate. The two literature inputs remain explicit. -/

public section

open scoped Matrix ComplexOrder

namespace TFIMCKG

theorem rod_critical_polynomial_gap_from_BG_and_DSS_proof
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg :=
  rod_polynomial_gap_of_exits_of_inputs hBG hDSS g hg
    (Wire.exits (tfim_thermalCriticalCoupling_pos hg.le) hg)

end TFIMCKG
