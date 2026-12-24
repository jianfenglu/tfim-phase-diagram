module
public import TFIMCKG.OrderedAnnulusContactJoin

/-! One named strictly positive prefactor for the fixed-mesh
contact joining lower bound. It is independent of box size,
perimeter length, and mesh refinement. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedAnnulusJoinPrefactor (K g ζ : ℝ) (w pad step depth : ℕ) : ℝ :=
  (1-Real.exp (-K))^2 * Real.exp (-4*g) *
    orderedAnnulusLineRate K g w ^ 2 *
    orderedAnnulusLineRate K g (pad+step) ^ 4 * Real.exp (-ζ*((2*depth:ℕ):ℝ))

theorem orderedAnnulusJoinPrefactor_pos {K g ζ : ℝ} (hK : 0 < K) (w pad step depth : ℕ) :
    0 < orderedAnnulusJoinPrefactor K g ζ w pad step depth := by
  have hBridge : 0 < 1-Real.exp (-K) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hK))
  have hLine (D : ℕ) : 0 < orderedAnnulusLineRate K g D := by
    unfold orderedAnnulusLineRate
    exact mul_pos (Real.exp_pos _) (pow_pos hBridge _)
  unfold orderedAnnulusJoinPrefactor
  exact mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hBridge _) (Real.exp_pos _))
    (pow_pos (hLine _) _)) (pow_pos (hLine _) _)) (Real.exp_pos _)

theorem orderedAnnulusJoinPrefactor_exact (K g ζ v₁ v₂ : ℝ) (w pad step depth l : ℕ) :
    ((1-Real.exp (-K))*v₁) * ((1-Real.exp (-K))*v₂) *
      (Real.exp (-4*g) *
        (orderedAnnulusLineRate K g w *
          ((orderedAnnulusLineRate K g (pad+step)^4 * Real.exp (-ζ*((2*depth:ℕ):ℝ))) *
          Real.exp (-ζ*(l:ℝ))) * orderedAnnulusLineRate K g w)) =
    orderedAnnulusJoinPrefactor K g ζ w pad step depth * v₁ * v₂ * Real.exp (-ζ*(l:ℝ)) := by
  unfold orderedAnnulusJoinPrefactor
  ring

end TFIMCKG
