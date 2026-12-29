module
public import TFIMCKG.Unconditional.DSS.Conditioning
public import TFIMCKG.Unconditional.DSS.Mixture

/-! # One-site tilting of the two conditional means

A tilt does not change either of the conditional magnetizations. The distance
to the plus-pinned value shrinks by the relative partition sum `tiltDen`. -/

@[expose] public noncomputable section
namespace TFIMCKG.FiniteDSS

variable {V : Type} [Fintype V] [DecidableEq V]
variable (A : V → V → ℝ) (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0)

/-- Probability of the plus spin at the indicated vertex. -/
def plusProb (h : V → ℝ) (v : V) : ℝ :=
  mass A h v true / (mass A h v true + mass A h v false)

theorem plusProb_pos (h : V → ℝ) (v : V) : 0 < plusProb A h v :=
  div_pos (mass_pos A h v true) (add_pos (mass_pos A h v true) (mass_pos A h v false))

theorem plusProb_le_one (h : V → ℝ) (v : V) : plusProb A h v ≤ 1 :=
  (div_le_one (add_pos (mass_pos A h v true) (mass_pos A h v false))).mpr
    (le_add_of_nonneg_right (mass_pos A h v false).le)

omit [Fintype V] in
private theorem cutField_toggle (h : V → ℝ) (v : V) (b : Bool) (t : ℝ) :
    cutField A (disorderedDSSFieldToggle h v t) v b = cutField A h v b := by
  funext i
  simp [cutField, disorderedDSSFieldToggle, i.property]

private theorem pin_toggle (h : V → ℝ) (x v : V) (b : Bool) (t : ℝ) :
    pin A (disorderedDSSFieldToggle h v t) x v b = pin A h x v b := by
  simp only [pin, cutField_toggle]

private theorem mass_toggle (h : V → ℝ) (v : V) (b : Bool) (t : ℝ) :
    mass A (disorderedDSSFieldToggle h v t) v b = Real.exp (t * spin b) * mass A h v b := by
  rw [mass, cutField_toggle, mass]
  simp only [disorderedDSSFieldToggle, ite_true, add_mul, Real.exp_add]
  ring

private theorem tilt_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u w t : ℝ) :
    (Real.exp t * a * u + Real.exp (-t) * b * w) / (Real.exp t * a + Real.exp (-t) * b) =
      u - (u - (a*u + b*w) / (a+b)) / tiltDen (a / (a+b)) t := by
  have e : tiltDen (a / (a+b)) t = (Real.exp (2*t) * a + b) / (a+b) := by
    unfold tiltDen
    field_simp
    ring
  rw [e, Real.exp_neg, two_mul, Real.exp_add]
  field_simp
  ring

include hs hd

theorem mag_eq_plusProb (h : V → ℝ) (v : V) :
    mag A h v = 2 * plusProb A h v - 1 := by
  rw [mag_split A hs hd h v v, plusProb]
  have hZ := add_pos (mass_pos A h v true) (mass_pos A h v false)
  simp only [pin, dite_eq_left rfl, spin, Bool.false_eq_true, ite_false, ite_true]
  field_simp
  ring

theorem mag_le_pin (h : V → ℝ) (x v : V)
    (hp : pin A h x v false ≤ pin A h x v true) :
    mag A h x ≤ pin A h x v true := by
  rw [mag_split A hs hd h x v, div_le_iff₀ (add_pos (mass_pos A h v true) (mass_pos A h v false))]
  linarith only [mul_le_mul_of_nonneg_left hp (mass_pos A h v false).le]

/-- A finite field tilt interpolates between the original and pinned means. -/
theorem mag_toggle (h : V → ℝ) (x v : V) (t : ℝ) :
    mag A (disorderedDSSFieldToggle h v t) x =
      pin A h x v true - (pin A h x v true - mag A h x) / tiltDen (plusProb A h v) t := by
  rw [mag_split A hs hd _ x v, mag_split A hs hd h x v, plusProb]
  simp only [pin_toggle, mass_toggle, spin, Bool.false_eq_true, ite_true, ite_false, mul_one,
    mul_neg]
  exact tilt_ratio (mass_pos A h v true) (mass_pos A h v false) _ _ t

theorem mag_le_mag_toggle (h : V → ℝ) (x v : V) {t : ℝ} (ht : 0 ≤ t)
    (hp : pin A h x v false ≤ pin A h x v true) :
    mag A h x ≤ mag A (disorderedDSSFieldToggle h v t) x := by
  rw [mag_toggle A hs hd h x v t]
  have he := div_le_self (sub_nonneg.mpr (mag_le_pin A hs hd h x v hp))
    (one_le_tiltDen (plusProb_pos A h v).le ht)
  linarith only [he]

/-- The denominator comparison is enough for the upper mixture bound, using
only the ordering of the conditional means. -/
theorem mag_toggle_le (h : V → ℝ) (x v : V) {t u d : ℝ}
    (hp : pin A h x v false ≤ pin A h x v true)
    (hc : tiltDen (plusProb A h v) t ≤ d * tiltDen (plusProb A h v) u) :
    mag A (disorderedDSSFieldToggle h v t) x ≤
      (1 / d) * mag A (disorderedDSSFieldToggle h v u) x +
      (1 - 1 / d) * pin A h x v true := by
  rw [mag_toggle A hs hd h x v t, mag_toggle A hs hd h x v u]
  have he := div_le_div_of_nonneg_left (sub_nonneg.mpr (mag_le_pin A hs hd h x v hp))
    (tiltDen_pos (plusProb_pos A h v) (plusProb_le_one A h v) t) hc
  refine (sub_le_sub_left he _).trans_eq ?_
  ring

end TFIMCKG.FiniteDSS
