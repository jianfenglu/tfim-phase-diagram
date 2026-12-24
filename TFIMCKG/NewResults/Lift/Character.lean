module

public import TFIMCKG.NewResults.Lift.Mean

/-!
# Selecting the class (1,0) on the lift

Appendix J.9.5, L5415–5442. The sum of the two signs on the doubled
volume isolates exactly one exceptional joint class. This identity
precedes any estimates on its probability.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (p q : E → Bool)

/-- A consistent support, odd half-winding and zero transverse parity. -/
def liftException (Q U : E → Bool) : Prop :=
  (∃ x, fkTwistCompatible s d p U x) ∧
    liftBit s d p Q U = 1 ∧ seamCharge Q q = 0

variable [Fintype V] [DecidableEq V] (J : E → ℝ)

theorem lifted_character_sum :
    let Z := Real.exp (2 * fieldLogZ s d J 0)
    (∑ x, ∑ y, signedLiftWeight s d J p x y) / Z +
        (∑ x, ∑ y, signedLiftWeight s d (sheetSign q * J) p x y) / Z =
      signedRatio s d J p + signedRatio s d J (exteriorSpinXor p q) * signedRatio s d J q -
        4 * pooledMean s d J (fun Q U => if liftException s d p q Q U then 1 else 0) := by
  dsimp only
  rw [← pooledMean_half, ← pooledMean_lift, ← pooledMean_charge,
    ← pooledMean_compatible, ← smul_eq_mul, ← map_smul, ← map_add, ← map_add, ← map_sub]
  refine congrArg (pooledMean s d J) ?_
  funext Q U
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,liftException]
  by_cases hx : ∃ x, fkTwistCompatible s d p U x
  · simp only [hx, ↓reduceIte, true_and,simonChar_add]
    rcases simonBit_eq_zero_or_one (liftBit s d p Q U) with h|h <;>
      rcases simonBit_eq_zero_or_one (seamCharge Q q) with t|t <;>
      norm_num [h,t,simonChar_zero,simonChar_one,spin]
  · simp [hx]

end TFIMCKG
