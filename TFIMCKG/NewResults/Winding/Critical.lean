module

public import TFIMCKG.NewResults.Currents.Pressure
public import TFIMCKG.NewResults.Winding.Relative

/-!
# Critical squares and the relative lift

Appendix I.3.3 and J.9. The square input to the finite block
argument follows from the diagonal lifts and subcritical decay.
The remaining relative cover estimate concerns long rectangles.
-/

public section
namespace TFIMCKG
open Filter

theorem exists_squarePressureBound (K : ℝ) {g : ℝ} (hg : 0 < g) :
    ∃ C, 0 ≤ C ∧ SquarePressureBound K g C := by
  obtain ⟨C,hC,h⟩ := exists_uniform_squareDefect hg.le
  exact ⟨C,hC,fun k hk _ L hL => Eventually.of_forall fun M =>
    (h g hg le_rfl k hk M L (by omega)).2⟩

theorem critical_square_estimates (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ L, ∀ᶠ M in atTop,
      SquareEstimates (tfimThermalCriticalCoupling g) g M L C := by
  obtain ⟨C,hC,h⟩ := exists_squarePressureBound (tfimThermalCriticalCoupling g) hg
  exact ⟨C+2,by positivity,h.critical hBG hC hg⟩

theorem rod_polynomial_gap_of_relative_of_inputs
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g)
    (hr : RelativeCoverBound (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg :=
  rod_polynomial_gap_of_pressure_and_relative_of_inputs hBG hDSS g hg
    (exists_squarePressureBound _ hg) hr

end TFIMCKG
