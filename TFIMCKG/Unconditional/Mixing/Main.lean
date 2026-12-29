module

public import TFIMCKG.Unconditional.Mixing.Disordered
public import TFIMCKG.Unconditional.Mixing.Critical
public import TFIMCKG.Unconditional.Mixing.Ordered

/-!
# Worst-case Gaussian CKG mixing on the square

The five bounds of Theorem 1.1 in dimension two. The mixing time is the
infimum over nonnegative times of the half trace-norm criterion on all
initial states. See `Mixing.mixingTime_eq_inf_sup` for the supremum form.
The order of quantifiers makes every constant uniform in the side length,
boundary condition and accuracy. No hypotheses are supplied by the caller.
-/
public section
namespace TFIMCKG
open Mixing

/-- Theorem 1.1 for the two-dimensional TFIM with free or periodic boundaries. -/
theorem tfim_mixing_2d :
    (∀ K g : ℝ, 0 ≤ K → 0 < g → K < tfimThermalCriticalCoupling g →
      ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary), 1 ≤ L →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          mixingTime L b K g ε ≤ C * (Real.log L + Real.log (1/ε))) ∧
    (∀ g : ℝ, 0 ≤ g →
      ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) (b : Boundary), 8 ≤ L →
        c * (L:ℝ)^2 / (Real.log L)^2 ≤
          mixingTime L b (tfimThermalCriticalCoupling g) g (1/4)) ∧
    (∀ g : ℝ, 0 < g →
      ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary), 1 ≤ L →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          mixingTime L b (tfimThermalCriticalCoupling g) g ε ≤
            C * Real.rpow ((L:ℝ)+2) C * (1+Real.log (1/ε))) ∧
    (∀ K g : ℝ, 0 < g → tfimThermalCriticalCoupling g < K →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (L : ℕ) (b : Boundary), N ≤ L →
        Real.exp (c*L) ≤ mixingTime L b K g (1/4)) ∧
    (∀ K g : ℝ, 0 ≤ K → 0 < g →
      ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (b : Boundary), 3 ≤ L →
        mixingTime L b K g (1/4) ≤ Real.exp (C*L)) :=
  ⟨rapidMixing, criticalSlowdown, criticalMixing, orderedSlowdown, exponentialUpper⟩

end TFIMCKG
