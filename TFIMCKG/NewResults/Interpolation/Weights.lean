module

public import TFIMCKG.NewResults.Interpolation.Columns
public import TFIMCKG.NewResults.Schatten.Ideal

/-! Choice of probability weights in the finite Schatten strip argument. -/

public section

namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}

/-- Normalize the column moments. The real nonnegative values of the
scalar tests at the interpolation point align all the phases. -/
theorem exists_schatten_interpolation_weights (X : Matrix n n ℂ) (hm : 0 < m)
    (hx : 0 < schattenEven m X) :
    ∃ (f : n → Matrix n n ℂ →L[ℂ] ℂ) (w : n → ℝ),
      (∀ i Y, ‖f i Y‖ ≤ ‖Y‖) ∧
      (∀ Y, ∑ i, ‖f i Y‖ ^ 2 ≤ ‖gaussianVectorizeEquiv n Y‖ ^ 2) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, ((w i ^ (1 - (2 * (m : ℝ))⁻¹) : ℝ) : ℂ) * f i X = (schattenEven m X : ℂ) := by
  obtain ⟨f, hop, hhs, hphase, hsum⟩ := exists_interpolation_columns X m hm
  let D := schattenEven m X
  let s := (2 * (m : ℝ))⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : s ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 2*m))
  let w (i : n) := (‖f i X‖ / D) ^ (2*m)
  have hw (i) : 0 ≤ w i := pow_nonneg (div_nonneg (norm_nonneg _) hx.le) _
  have hsumw : ∑ i, w i = 1 := by
    simp only [w, div_pow, ← Finset.sum_div, hsum]
    exact div_self (pow_ne_zero _ hx.ne')
  have hroot (i) : (w i)^s = ‖f i X‖ / D := by
    unfold w
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg (norm_nonneg _) hx.le)]
    simp only [s, D, Nat.cast_mul, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity :
      2 * (m : ℝ) ≠ 0), Real.rpow_one]
  have hterm (i) : (w i)^(1-s) * ‖f i X‖ = w i * D := by
    have h := (eq_div_iff hx.ne').mp (hroot i)
    rw [← h, ← mul_assoc, ← Real.rpow_add_of_nonneg (hw i) (sub_nonneg.mpr hs') hs.le,
      sub_add_cancel, Real.rpow_one]
  refine ⟨f, w, hop, hhs, hw, hsumw, ?_⟩
  calc
    _ = ∑ i, ((w i * D : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hphase, ← Complex.ofReal_mul, hterm]
    _ = _ := by rw [← Complex.ofReal_sum, ← Finset.sum_mul, hsumw, one_mul]

end TFIMCKG
