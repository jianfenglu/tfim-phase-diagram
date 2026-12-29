module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Mixture coefficients for a single field increment

In the induction of Ding–Song–Sun, §2, use plus-spin probabilities in the two
systems, after reversing all spins of the second. The common shift in Lemma 2.1
can then be chosen explicitly using the tangent line to the exponential. -/

@[expose] public noncomputable section
namespace TFIMCKG.FiniteDSS

/-- Relative partition sum when the plus weight is multiplied by `exp (2*t)`. -/
def tiltDen (p t : ℝ) : ℝ := 1 + (Real.exp (2*t) - 1) * p

theorem tiltDen_pos {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (t : ℝ) :
    0 < tiltDen p t := by
  unfold tiltDen
  linarith only [hp', mul_pos (Real.exp_pos (2*t)) hp]

theorem one_le_tiltDen {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    1 ≤ tiltDen p t :=
  le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hp)

private theorem tiltDen_le {p q z t u : ℝ} (hp : 0 < p) (hq : 0 < q) (hz : 0 < z)
    (hz' : z ≤ 1) (h : p + q ≤ 2*z) (ht : 0 ≤ t)
    (hu : 2*u * tiltDen z t = (Real.exp (2*t) - 1) * ((p-q)/(p+q))) :
    tiltDen p t ≤ tiltDen z t * tiltDen p u := by
  have he : 0 ≤ Real.exp (2*t) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hdiff : p - z ≤ (p-q)/(p+q) * p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (p-q), mul_le_mul_of_nonneg_right h (add_pos hp hq).le]
  have hlin : (Real.exp (2*t) - 1) * (p-z) ≤
      (Real.exp (2*u) - 1) * tiltDen z t * p := by
    calc
      _ ≤ (Real.exp (2*t) - 1) * ((p-q)/(p+q) * p) :=
        mul_le_mul_of_nonneg_left hdiff he
      _ = 2*u * tiltDen z t * p := by rw [hu, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith only [Real.add_one_le_exp (2*u)]) (tiltDen_pos hz hz' t).le) hp.le
  unfold tiltDen at *
  linarith only [hlin]

/-- A single adjustment of the background fields suffices simultaneously for
both systems. In the reversed system the shift has the opposite sign. -/
theorem exists_shift {p q z t : ℝ} (hp : 0 < p) (hq : 0 < q) (hz : 0 < z)
    (hz' : z ≤ 1) (h : p + q ≤ 2*z) (ht : 0 ≤ t) :
    ∃ u : ℝ, tiltDen p t ≤ tiltDen z t * tiltDen p u ∧
      tiltDen q t ≤ tiltDen z t * tiltDen q (-u) := by
  let u := ((Real.exp (2*t) - 1) * ((p-q)/(p+q))) / (2 * tiltDen z t)
  have hu : 2*u * tiltDen z t = (Real.exp (2*t) - 1) * ((p-q)/(p+q)) := by
    rw [mul_comm 2, mul_assoc]
    exact div_mul_cancel₀ _ (mul_pos (by norm_num) (tiltDen_pos hz hz' t)).ne'
  refine ⟨u, tiltDen_le hp hq hz hz' h ht hu,
    tiltDen_le hq hp hz hz' (by rwa [add_comm]) ht ?_⟩
  rw [mul_neg, neg_mul, hu, add_comm q, ← neg_sub p q, neg_div, mul_neg]

end TFIMCKG.FiniteDSS
