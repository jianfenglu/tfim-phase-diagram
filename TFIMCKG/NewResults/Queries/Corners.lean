module

public import TFIMCKG.DisorderedIsingBoundaryResponse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Four corners of a finite log partition

In Appendix L.2.5, pp. 158–159, L5834, the center and the boundary change
two fields independently. Two applications of the mean value theorem identify
their mixed difference with a connected covariance at an interior pair of
interpolation parameters. The base weight may vanish on forbidden configurations.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {Ω : Type*}

/-- Unnormalized weights for two independently interpolated fields. -/
def tiltedWeight (w A B : Ω → ℝ) (s t : ℝ) (x : Ω) : ℝ :=
  w x * Real.exp (s * A x + t * B x)

variable [Fintype Ω]

/-- Partition function along the two field increments. -/
def tiltedPartition (w A B : Ω → ℝ) (s t : ℝ) : ℝ :=
  disorderedBridgeNormalizer w (fun x => s * A x + t * B x)

/-- Normalized finite law along the same interpolation. -/
def tiltedLaw (w A B : Ω → ℝ) (s t : ℝ) : Ω → ℝ :=
  disorderedBridgeTilt w (fun x => s * A x + t * B x)

theorem tiltedPartition_eq_sum (w A B : Ω → ℝ) (s t : ℝ) :
    tiltedPartition w A B s t = ∑ x, tiltedWeight w A B s t x := rfl

theorem tiltedLaw_apply (w A B : Ω → ℝ) (s t : ℝ) (x : Ω) :
    tiltedLaw w A B s t x = tiltedWeight w A B s t x / tiltedPartition w A B s t := rfl

theorem disorderedLawMean_tiltedLaw_eq_div (w A B F : Ω → ℝ) (s t : ℝ) :
    disorderedLawMean (tiltedLaw w A B s t) F =
      (∑ x, tiltedWeight w A B s t x * F x) / tiltedPartition w A B s t := by
  simp only [disorderedLawMean, tiltedLaw_apply, div_mul_eq_mul_div, Finset.sum_div]

variable {w : Ω → ℝ}

theorem tiltedPartition_pos (A B : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∃ x, 0 < w x)
    (s t : ℝ) : 0 < tiltedPartition w A B s t := by
  obtain ⟨x, hx⟩ := hp
  rw [tiltedPartition_eq_sum]
  exact Finset.sum_pos' (fun y _ => mul_nonneg (hw y) (Real.exp_pos _).le)
    ⟨x, Finset.mem_univ _, mul_pos hx (Real.exp_pos _)⟩

theorem tiltedLaw_finiteLaw (A B : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∃ x, 0 < w x)
    (s t : ℝ) : disorderedFiniteLaw (tiltedLaw w A B s t) := by
  have hZ := tiltedPartition_pos A B hw hp s t
  refine ⟨fun x => div_nonneg (mul_nonneg (hw x) (Real.exp_pos _).le) hZ.le, ?_⟩
  simp only [tiltedLaw_apply, ← Finset.sum_div, ← tiltedPartition_eq_sum, div_self hZ.ne']

/-- The first partial derivative of the log partition is the mean of the first field. -/
theorem log_tiltedPartition_hasDerivAt_left (A B : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hp : ∃ x, 0 < w x) (s t : ℝ) :
    HasDerivAt (fun r => Real.log (tiltedPartition w A B r t))
      (disorderedLawMean (tiltedLaw w A B s t) A) s := by
  have hZ : HasDerivAt (fun r => tiltedPartition w A B r t)
      (∑ x, tiltedWeight w A B s t x * A x) s := by
    simp only [tiltedPartition_eq_sum]
    apply HasDerivAt.fun_sum
    intro x _
    simpa only [tiltedWeight, one_mul, mul_assoc] using
      ((((hasDerivAt_id' s).mul_const (A x)).add_const (t * B x)).exp.const_mul (w x))
  rw [disorderedLawMean_tiltedLaw_eq_div]
  exact hZ.log (tiltedPartition_pos A B hw hp s t).ne'

/-- Factoring out the partition at `(s,0)` makes the second tilt a one-field
interpolation of a probability law, even when the original weight is unnormalized. -/
theorem disorderedFiniteFieldMean_tiltedLaw (A B F : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hp : ∃ x, 0 < w x) (s t : ℝ) :
    disorderedFiniteFieldMean (tiltedLaw w A B s 0) B F t =
      disorderedLawMean (tiltedLaw w A B s t) F := by
  have h (x : Ω) : tiltedWeight w A B s 0 x * Real.exp (t * B x) =
      tiltedWeight w A B s t x := by
    simp only [tiltedWeight, zero_mul, add_zero, Real.exp_add, mul_assoc]
  rw [disorderedLawMean_tiltedLaw_eq_div]
  simp only [disorderedFiniteFieldMean, tiltedLaw_apply, div_mul_eq_mul_div, h,
    ← Finset.sum_div, ← tiltedPartition_eq_sum]
  exact div_div_div_cancel_right₀ (tiltedPartition_pos A B hw hp s 0).ne' _ _

/-- Differentiating an observable's mean in the second field yields its
connected covariance with the corresponding increment. -/
theorem disorderedLawMean_tiltedLaw_hasDerivAt_right (A B F : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hp : ∃ x, 0 < w x) (s t : ℝ) :
    HasDerivAt (fun r => disorderedLawMean (tiltedLaw w A B s r) F)
      (disorderedLawCov (tiltedLaw w A B s t) F B) t := by
  have hq := tiltedLaw_finiteLaw A B hw hp s 0
  have hd := disorderedFiniteFieldMean_hasDerivAt _ B F hq.1 hq.2 t
  have he (G : Ω → ℝ) : disorderedFiniteFieldMean (tiltedLaw w A B s 0) B G =
      fun r => disorderedLawMean (tiltedLaw w A B s r) G :=
    funext (disorderedFiniteFieldMean_tiltedLaw A B G hw hp s)
  simpa only [disorderedFiniteFieldCov, he, disorderedLawCov] using hd

private theorem exists_unit_sub_eq_of_hasDerivAt (f g : ℝ → ℝ)
    (h : ∀ r, HasDerivAt f (g r) r) : ∃ r ∈ Set.Ioo (0 : ℝ) 1, f 1 - f 0 = g r := by
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => h x)
  exact ⟨r, hr, by simpa only [sub_zero, div_one] using he.symm⟩

/-- The mixed difference is attained by a covariance inside the open unit square. -/
theorem log_tiltedPartition_four_corners_eq_cov (A B : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hp : ∃ x, 0 < w x) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      Real.log (tiltedPartition w A B 1 1) - Real.log (tiltedPartition w A B 0 1) -
        (Real.log (tiltedPartition w A B 1 0) - Real.log (tiltedPartition w A B 0 0)) =
      disorderedLawCov (tiltedLaw w A B s t) A B := by
  obtain ⟨s, hs, he⟩ := exists_unit_sub_eq_of_hasDerivAt
    (fun r => Real.log (tiltedPartition w A B r 1) - Real.log (tiltedPartition w A B r 0))
    (fun r => disorderedLawMean (tiltedLaw w A B r 1) A - disorderedLawMean (tiltedLaw w A B r 0) A)
    (fun r => (log_tiltedPartition_hasDerivAt_left A B hw hp r 1).sub
      (log_tiltedPartition_hasDerivAt_left A B hw hp r 0))
  obtain ⟨t, ht, he'⟩ := exists_unit_sub_eq_of_hasDerivAt _ _
    (disorderedLawMean_tiltedLaw_hasDerivAt_right A B A hw hp s)
  refine ⟨s, hs, t, ht, ?_⟩
  rw [sub_sub_sub_comm]
  exact he.trans he'

/-- A uniform connected covariance bound controls the four-corner difference
with the same constant. -/
theorem abs_log_tiltedPartition_four_corners_le (A B : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hp : ∃ x, 0 < w x) {ε : ℝ}
    (hcov : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |disorderedLawCov (tiltedLaw w A B s t) A B| ≤ ε) :
    |Real.log (tiltedPartition w A B 1 1) - Real.log (tiltedPartition w A B 0 1) -
      (Real.log (tiltedPartition w A B 1 0) - Real.log (tiltedPartition w A B 0 0))| ≤ ε := by
  obtain ⟨s, hs, t, ht, he⟩ := log_tiltedPartition_four_corners_eq_cov A B hw hp
  rw [he]
  exact hcov s (Set.Ioo_subset_Icc_self hs) t (Set.Ioo_subset_Icc_self ht)

theorem disorderedLawCov_comm (q F G : Ω → ℝ) :
    disorderedLawCov q F G = disorderedLawCov q G F := by
  unfold disorderedLawCov
  rw [mul_comm (disorderedLawMean q F), show (fun x => F x * G x) =
    (fun x => G x * F x) from funext fun x => mul_comm _ _]

variable {I J : Type*} [Fintype I] [Fintype J]

theorem abs_disorderedLawCov_sum_le (q F : Ω → ℝ) (G : J → Ω → ℝ) (b : J → ℝ)
    {c : ℝ} (h : ∀ j, |disorderedLawCov q F (G j)| ≤ c) :
    |disorderedLawCov q F (fun x => ∑ j, b j * G j x)| ≤ (∑ j, |b j|) * c := by
  rw [disorderedLawCov_linear, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

/-- Bilinearity charges the absolute field increments on each side separately. -/
theorem abs_disorderedLawCov_sum_sum_le (q : Ω → ℝ) (F : I → Ω → ℝ) (G : J → Ω → ℝ)
    (a : I → ℝ) (b : J → ℝ) {c : ℝ} (h : ∀ i j, |disorderedLawCov q (F i) (G j)| ≤ c) :
    |disorderedLawCov q (fun x => ∑ i, a i * F i x) (fun x => ∑ j, b j * G j x)| ≤
      (∑ i, |a i|) * (∑ j, |b j|) * c := by
  rw [disorderedLawCov_comm, mul_assoc]
  apply abs_disorderedLawCov_sum_le
  intro i
  rw [disorderedLawCov_comm]
  exact abs_disorderedLawCov_sum_le q (F i) G b (h i)

/-- Four-corner estimate for two finite families of field increments, possibly
on different index types. Each pair is tested in the fully interpolated law. -/
theorem abs_log_tiltedPartition_four_corners_le_of_pairwise
    (F : I → Ω → ℝ) (G : J → Ω → ℝ) (a : I → ℝ) (b : J → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hp : ∃ x, 0 < w x) {c : ℝ}
    (hcov : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      |disorderedLawCov
        (tiltedLaw w (fun x => ∑ i, a i * F i x) (fun x => ∑ j, b j * G j x) s t)
        (F i) (G j)| ≤ c) :
    let A := fun x => ∑ i, a i * F i x
    let B := fun x => ∑ j, b j * G j x
    |Real.log (tiltedPartition w A B 1 1) - Real.log (tiltedPartition w A B 0 1) -
      (Real.log (tiltedPartition w A B 1 0) - Real.log (tiltedPartition w A B 0 0))| ≤
        (∑ i, |a i|) * (∑ j, |b j|) * c := by
  intro A B
  exact abs_log_tiltedPartition_four_corners_le A B hw hp fun s hs t ht =>
    abs_disorderedLawCov_sum_sum_le _ F G a b (hcov s hs t ht)

end TFIMCKG
