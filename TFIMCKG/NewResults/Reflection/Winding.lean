module

public import TFIMCKG.NewResults.Reflection.Walk
import TFIMCKG.NewResults.Currents.Coordinates

/-!
# Integer winding vectors of projected walks

Appendix J.3.2, p. 123, L4986. Lifting each oriented step records its
signed crossing of a coordinate seam. For closed walks the displacement
is thus the winding vector multiplied coordinatewise by the periods.
-/

public section
namespace TFIMCKG
open SpatialGrid

variable {w h M : ℕ}

/-- A step across the seam adds one full period to the lifted endpoint. -/
theorem finRotate_integer_step {n : ℕ} (i : Fin n) :
    (i.val : ℤ) + 1 = (finRotate n i).val + (if wrap i then (1 : ℤ) else 0) * n := by
  have hv := finRotate_val_add_wrap i
  cases hw : wrap i <;> simp [hw] at hv ⊢ <;> omega

/-- Integer coordinates of the endpoint in the lift starting at `x`. -/
theorem TraceWalk.winding_coordinates {P : CylinderShape w h M}
    {x y : CylinderVertex w h} {a b : ℤ} (p : TraceWalk P x y a b) :
    ∃ i j : ℤ, (x.1.val : ℤ) + a = y.1.val + i * w ∧
      (x.2.val : ℤ) + b = y.2.val + j * h := by
  induction p with
  | east x _ =>
    refine ⟨_, 0, finRotate_integer_step x.1, ?_⟩
    change (x.2.val : ℤ) + 0 = x.2.val + 0 * h
    rw [zero_mul]
  | north x _ =>
    refine ⟨0, _, ?_, finRotate_integer_step x.2⟩
    change (x.1.val : ℤ) + 0 = x.1.val + 0 * w
    rw [zero_mul]
  | nil x => exact ⟨0, 0, by simp⟩
  | rev _ ih =>
    obtain ⟨i, j, hi, hj⟩ := ih
    refine ⟨-i, -j, ?_, ?_⟩ <;> rw [neg_mul] <;> omega
  | append _ _ ih ih' =>
    obtain ⟨i, j, hi, hj⟩ := ih
    obtain ⟨k, l, hk, hl⟩ := ih'
    refine ⟨i+k, j+l, ?_, ?_⟩ <;> rw [add_mul] <;> omega

private theorem traceDisplacement.winding {P : CylinderShape w h M} {a b : ℤ}
    (p : traceDisplacement P a b) : ∃ i j : ℤ, a = i * w ∧ b = j * h := by
  obtain ⟨_, q⟩ := p
  obtain ⟨i, j, hi, hj⟩ := q.winding_coordinates
  exact ⟨i, j, add_left_cancel hi, add_left_cancel hj⟩

theorem traceDisplacement.periods [NeZero w] [NeZero h] {P : CylinderShape w h M} {a b : ℤ}
    (p : traceDisplacement P a b) : (w : ℤ) ∣ a ∧ (h : ℤ) ∣ b := by
  obtain ⟨i, j, rfl, rfl⟩ := p.winding
  exact ⟨dvd_mul_left _ _, dvd_mul_left _ _⟩

/-- Two winding vectors are independent precisely when their determinant
is nonzero. Scaling by the two positive periods preserves this test. -/
theorem fullTraceRank_iff_winding [NeZero w] [NeZero h] {P : CylinderShape w h M} :
    FullTraceRank P ↔ ∃ i j k l : ℤ, traceDisplacement P (i * w) (j * h) ∧
      traceDisplacement P (k * w) (l * h) ∧ i * l ≠ j * k := by
  have det (i j k l : ℤ) : i * w * (l * h) ≠ j * h * (k * w) ↔ i * l ≠ j * k := by
    rw [mul_mul_mul_comm i, mul_mul_mul_comm j, mul_comm (h : ℤ) (w : ℤ)]
    exact not_congr (mul_left_inj' (mul_ne_zero (Int.ofNat_ne_zero.mpr (NeZero.ne w))
      (Int.ofNat_ne_zero.mpr (NeZero.ne h))))
  constructor
  · rintro ⟨a, b, c, d, hp, hq, hn⟩
    obtain ⟨i, j, rfl, rfl⟩ := hp.winding
    obtain ⟨k, l, rfl, rfl⟩ := hq.winding
    exact ⟨i, j, k, l, hp, hq, (det i j k l).mp hn⟩
  · rintro ⟨i, j, k, l, hp, hq, hn⟩
    exact ⟨_, _, _, _, hp, hq, (det i j k l).mpr hn⟩

end TFIMCKG
