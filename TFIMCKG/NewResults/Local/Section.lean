module

public import TFIMCKG.NewResults.Local.Bias

/-!
# Parity bias at a fixed exterior

Finite comparison for the shell argument in Appendix J.9.4, p. 141,
L5402–L5407. A single Fourier projection and the signed source estimate
control either parity, uniformly in every exterior edge assignment.
-/

public section
namespace TFIMCKG

open scoped Classical

/-- Fourier projection onto one value of a seam charge inside any event. -/
theorem two_mul_cycleMass_charge {V E : Type} [Fintype E] (s d : E → V)
    (J : E → ℝ) (A : (E → Bool) → Prop) (p : E → Bool) (b : SimonBit) :
    2 * orderedMeasuredEventMass (cycleMass s d J) (fun Q => A Q ∧ seamCharge Q p = b) =
      orderedMeasuredEventMass (cycleMass s d J) A +
        simonChar false b * orderedMeasuredEventMass (cycleMass s d (sheetSign p * J)) A := by
  simp only [orderedMeasuredEventMass, Finset.mul_sum, ← Finset.sum_add_distrib, cycleMass_signed]
  refine Finset.sum_congr rfl fun Q _ => ?_
  by_cases hA : A Q
  · rcases simonBit_eq_zero_or_one b with rfl | rfl <;>
      rcases simonBit_eq_zero_or_one (seamCharge Q p) with h | h <;>
      simp [hA, h, simonChar_zero, simonChar_one, spin, two_mul]
  · simp only [hA, false_and, ↓reduceIte, mul_zero, add_zero]

/-- Fixing all edges outside `D` leaves the mass of either charge at most
`(1 + signedRatio) / 2` times the mass of that exterior, using only the
couplings on `D` for the ratio. No positivity of the exterior mass is needed. -/
theorem cycleMass_bias_bound {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (s d : E → V) {J : E → ℝ} (hJ : 0 ≤ J) (D : Set E) (p R : E → Bool) (b : SimonBit) :
    let Jd := fun e => if e ∈ D then J e else 0
    let A := fun Q : E → Bool => ∀ e, e ∉ D → Q e = R e
    orderedMeasuredEventMass (cycleMass s d J) (fun Q => A Q ∧ seamCharge Q p = b) ≤
      ((1 + signedRatio s d Jd p) / 2) * orderedMeasuredEventMass (cycleMass s d J) A := by
  intro Jd A
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
  rw [two_mul_cycleMass_charge, ← mul_assoc, mul_div_cancel₀ _ (by norm_num), add_mul, one_mul]
  refine add_le_add le_rfl ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_simonChar, one_mul]
  exact abs_cycleMass_exterior_le s d hJ D p R

end TFIMCKG
