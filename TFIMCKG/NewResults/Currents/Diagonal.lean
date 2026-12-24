module

public import TFIMCKG.NewResults.Currents.SumBound
import TFIMCKG.NewResults.Mask.Cochain

/-!
# Lower bound for the diagonal two-sheet cover

Appendix I.3.2, pp. 110–111, L4606–4617. When the two axial partitions
agree, (I.6) either bounds the diagonal directly or bounds both axes.
In the latter case the cover association inequality (I.5) gives the
square of the axial lower bound.
-/

public section
namespace TFIMCKG

private theorem diagonal_bound_of_sum {Z A D c : ℝ} (hZ : 0 < Z) (hc : 0 < c) (hc' : c ≤ 1)
    (hsum : c / 4 * Z ≤ A + A + D) (hmul : A * A ≤ D * Z) :
    Z * (c / 12) ^ 2 ≤ D := by
  have hu : 0 ≤ c / 12 := by positivity
  rcases le_total (c / 12 * Z) D with hD | hD
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (sq_le hu (by linarith only [hc'])) hZ.le).trans hD
  · have hA : c / 12 * Z ≤ A := by linarith only [hsum, hD]
    apply (mul_le_mul_iff_left₀ hZ).mp
    calc
      _ = (c / 12 * Z) ^ 2 := by ring
      _ ≤ A ^ 2 := pow_le_pow_left₀ (mul_nonneg hu hZ.le) hA 2
      _ ≤ D * Z := by rw [sq]; exact hmul

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (s d : E → V) {J : E → ℝ}

/-- The diagonal log partition is bounded below by the ordinary two-copy
log partition plus the logarithm of the squared axial constant. -/
theorem diagonal_cover_ge (hJ : 0 ≤ J) (p q : E → Bool) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hspan : SupportSpan s d J p q c)
    (heq : sheetPartition s d J p 0 0 = sheetPartition s d J q 0 0) :
    2 * fieldLogZ s d J 0 + Real.log ((c / 12) ^ 2) ≤
      Real.log (sheetPartition s d J (fun e => p e ^^ q e) 0 0) := by
  have hsum := cover_sum_ge s d hJ p q hc hspan
  have hmul := sheetPartition_twist_add_le s d hJ p q
  rw [heq] at hsum hmul
  rw [Real.le_log_iff_exp_le (sheetPartition_pos _ _ _ _ _ _), Real.exp_add,
    Real.exp_log (by positivity)]
  exact diagonal_bound_of_sum (Real.exp_pos _) hc hc' hsum hmul

end TFIMCKG
