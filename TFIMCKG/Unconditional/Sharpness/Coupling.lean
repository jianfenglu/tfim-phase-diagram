module

public import TFIMCKG.Unconditional.Sharpness.Conditional

/-! One step of the monotone coupling of two conditional Bernoulli bits.
The proof is algebraic and uses no representation by continuous random variables. -/
@[expose] public noncomputable section
namespace TFIMCKG.Sharpness

/-- Expected payoff under the increasing coupling of Bernoulli p and Bernoulli q.
The four payoffs are indexed by 00, 01, 10 and 11, respectively. -/
def coupled (p q a b c d : ℝ) : ℝ :=
  (1 - p - q + min p q) * a + (q - min p q) * b + (p - min p q) * c + min p q * d

theorem coupled_diag (p a b : ℝ) : coupled p p 0 a b 0 = 0 := by
  simp [coupled]

theorem coupled_neg (p q a b c d : ℝ) :
    coupled p q (-a) (-b) (-c) (-d) = -coupled p q a b c d := by
  unfold coupled
  ring

theorem coupled_add_second (p q a b c d u v : ℝ) :
    coupled p q (a+u) (b+v) (c+u) (d+v) =
    coupled p q a b c d + ((1-q)*u+q*v) := by
  unfold coupled
  ring

theorem coupled_mono {p q r a b c d A B C D : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (hqr : q ≤ r)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) (hab : A ≤ B) (hcd : C ≤ D) :
    coupled p q a b c d ≤ coupled p r A B C D := by
  have hw : 0 ≤ 1 - p - q + min p q := by
    rcases le_total p q with h|h
    · rw [min_eq_left h]; linarith [hq.2]
    · rw [min_eq_right h]; linarith [hp.2]
  have hmin : min p q ≤ min p r := min_le_min_left _ hqr
  have hdiff : min p r - min p q ≤ r - q := by
    rcases le_total p q with h|h
    · rw [min_eq_left h, min_eq_left (h.trans hqr)]; linarith
    · rw [min_eq_right h]; linarith [min_le_right p r]
  refine le_trans (b := coupled p q A B C D) ?_ ?_
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hw)
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (min_le_right ..))))
      (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (min_le_left ..))))
      (mul_le_mul_of_nonneg_left hd (le_min hp.1 hq.1))
  unfold coupled
  linarith only [mul_nonneg (sub_nonneg.mpr hdiff) (sub_nonneg.mpr hab),
    mul_nonneg (sub_nonneg.mpr hmin) (sub_nonneg.mpr hcd)]

/-- The cost of replacing common randomness by independent randomness.
Only the second marginal's variance appears. -/
theorem independent_le_coupled {p q a b c d u v : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hab : b ≤ a) (hcd : d ≤ c) (h : c+u ≤ d+v) :
    (1-p)*((1-q)*a + q*b) + p*((1-q)*c + q*d) ≤
      coupled p q a b c d + q*(1-q)*(v-u) := by
  have hmin : min p q - p*q ≤ q*(1-q) := by
    rcases le_total p q with h|h
    · rw [min_eq_left h]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hq.2)]
    · rw [min_eq_right h]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) hq.1]
  have hnon : 0 ≤ min p q - p*q := sub_nonneg.mpr (le_min
    (mul_le_of_le_one_right hp.1 hq.2) (mul_le_of_le_one_left hq.1 hp.2))
  have hgap : c-d-(a-b) ≤ v-u := by linarith
  have hdom := mul_le_mul_of_nonneg_left hgap hnon
  have hs := mul_le_mul_of_nonneg_right hmin (by linarith : 0 ≤ v-u)
  unfold coupled
  linarith only [hdom,hs]

end TFIMCKG.Sharpness
