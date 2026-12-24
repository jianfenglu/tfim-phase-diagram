module

public import TFIMCKG.NewResults.Lane.Critical
public import TFIMCKG.NewResults.Annulus.HostBound
public import TFIMCKG.NewResults.Radius.Sparse

/-!
# The elongated donor and the remaining exit estimate

Appendix J.8, L5279–5283 and L5349, and J.9.4, L5400–5411.
Every exterior partition has the same free lower bound. The circuit
uses only physical labels. The subsequent reduction leaves an exit
estimate on the original parity graph on failure of local welding.
-/

public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

theorem critical_annular_donor_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ T : ℕ, 2 ≤ T ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᶠ b : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ [NeZero (T*b+b+T*b)],
        ρ ≤ elbowOddProbability (T*b) b M K g ∧
        ρ ≤ elbowFreeProbability (T*b) b M K g ∧
        ∀ (R : Setoid (ElbowVertex (T*b) b M)),
          elbowFreeProbability (T*b) b M K g ≤
            orderedFKWireSliceAverage
              (Sum.elim (elbowSrc (T*b) b M) (orderedExteriorWireSrc R id))
              (Sum.elim (elbowDst (T*b) b M) (orderedExteriorWireDst R id))
              (Sum.elim (elbowCoupling (T*b) b M K g) (fun _ => 1))
              (fun U => if elbowCircuit (T*b) b M U then 1 else 0) :=
  (critical_annular_odd_of_inputs hBG g hg).free_and_wired
    (tfim_thermalCriticalCoupling_pos hg.le).le hg

theorem rod_polynomial_gap_of_exits_of_inputs
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g)
    (he : boxExitBound (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg :=
  rod_polynomial_gap_of_annulus_and_exits_of_inputs hBG hDSS g hg
    (critical_annular_odd_of_inputs hBG g hg) he

end TFIMCKG
