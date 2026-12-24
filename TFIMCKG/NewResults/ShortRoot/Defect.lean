module

public import TFIMCKG.NewResults.Schatten.Ideal
public import TFIMCKG.NewResults.Schatten.Triangle
public import TFIMCKG.ExteriorTruncatedWord

/-! The exponentially weighted defect and its product inequality in
Appendix L.2.2, L5784–5788. The imaginary time is s, the real time is v.
The intended specialization is s = 1 / (2m) and R = (Y²)^s. -/

@[expose] public noncomputable section

namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem schattenEven_nonneg (m : ℕ) (X : Matrix n n ℂ) : 0 ≤ schattenEven m X :=
  Real.rpow_nonneg (schattenEven_moment_nonneg _ _) _

theorem schattenEven_neg (m : ℕ) (X : Matrix n n ℂ) :
    schattenEven m (-X) = schattenEven m X := by
  simp only [schattenEven, Matrix.conjTranspose_neg, neg_mul_neg]

variable [Nonempty n]

omit [Nonempty n] in
theorem shortRoot_shift_time (Q A : Matrix n n ℂ) (s v : ℝ) :
    exteriorImaginaryHalf ((2*s) • Q) (heisenbergTime Q A v) =
    heisenbergTime Q (exteriorImaginaryHalf ((2*s) • Q) A) v := by
  unfold exteriorImaginaryHalf heisenbergTime
  rw [← Complex.coe_smul (2*s), smul_smul, smul_smul]
  simp only [← mul_assoc]
  rw [← exterior_exp_smul_add, ← exterior_exp_smul_add, add_comm]
  simp only [mul_assoc]
  rw [← exterior_exp_smul_add, ← exterior_exp_smul_add, add_comm (-Complex.I * (v : ℂ))]

/-- The matrix inside the p-norm in the clock supremum. -/
def shortRootClock (Q R A : Matrix n n ℂ) (s v : ℝ) : Matrix n n ℂ :=
  heisenbergTime Q A v * R - R * heisenbergTime Q (exteriorImaginaryHalf ((2*s) • Q) A) v

def shortRootClockDefect (m : ℕ) (Q R A : Matrix n n ℂ) (s : ℝ) : ℝ :=
  ⨆ v : ℝ, Real.exp (-(2 * Real.pi * s) * |v|) * schattenEven m (shortRootClock Q R A s v)

variable {m : ℕ} {s : ℝ} {Q : Matrix n n ℂ}

theorem shortRootClock_mul (Q R A B : Matrix n n ℂ) (s v : ℝ) :
    shortRootClock Q R (A * B) s v =
      heisenbergTime Q A v * shortRootClock Q R B s v +
        shortRootClock Q R A s v * heisenbergTime Q (exteriorImaginaryHalf ((2*s) • Q) B) v := by
  simp only [shortRootClock, exterior_imaginary_half_mul, heisenbergTime_mul]
  noncomm_ring

omit [Nonempty n] in
theorem shortRootClock_le (hm : 0 < m) (hQ : Q.IsHermitian)
    (R A : Matrix n n ℂ) (s v : ℝ) :
    schattenEven m (shortRootClock Q R A s v) ≤
      ‖A‖ * schattenEven m R + schattenEven m R * ‖exteriorImaginaryHalf ((2*s) • Q) A‖ := by
  rw [shortRootClock, sub_eq_add_neg]
  refine (schattenEven_add_le hm _ _).trans (add_le_add ?_ ?_)
  · simpa only [norm_heisenbergTime_spectral _ _ hQ] using
      schattenEven_mul_left_le hm (heisenbergTime Q A v) R
  · rw [schattenEven_neg]
    simpa only [norm_heisenbergTime_spectral _ _ hQ] using
      schattenEven_mul_right_le hm R (heisenbergTime Q (exteriorImaginaryHalf ((2*s) • Q) A) v)

omit [Nonempty n] in
theorem shortRootClock_le_defect (hm : 0 < m) (hs : 0 ≤ s) (hQ : Q.IsHermitian)
    (R A : Matrix n n ℂ) (v : ℝ) :
    Real.exp (-(2 * Real.pi * s) * |v|) * schattenEven m (shortRootClock Q R A s v) ≤
      shortRootClockDefect m Q R A s := by
  apply le_ciSup _ v
  refine ⟨‖A‖ * schattenEven m R + schattenEven m R * ‖exteriorImaginaryHalf ((2*s) • Q) A‖, ?_⟩
  rintro _ ⟨w, rfl⟩
  have he : Real.exp (-(2 * Real.pi * s) * |w|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (abs_nonneg w))
  exact (mul_le_of_le_one_left (schattenEven_nonneg _ _) he).trans
    (shortRootClock_le hm hQ R A s w)

omit [Nonempty n] in
theorem shortRoot_unshifted_le (hm : 0 < m) (hs : 0 ≤ s) (hQ : Q.IsHermitian)
    (R A : Matrix n n ℂ) :
    schattenEven m (A * R - R * exteriorImaginaryHalf ((2*s) • Q) A) ≤
      shortRootClockDefect m Q R A s := by
  simpa [shortRootClock, heisenbergTime] using shortRootClock_le_defect hm hs hQ R A 0

omit [Nonempty n] in
theorem shortRootClockDefect_nonneg (hm : 0 < m) (hs : 0 ≤ s) (hQ : Q.IsHermitian)
    (R A : Matrix n n ℂ) : 0 ≤ shortRootClockDefect m Q R A s :=
  (schattenEven_nonneg _ _).trans (shortRoot_unshifted_le hm hs hQ R A)

/-- The exact product inequality for d in L5788. No dimension factor
is introduced when taking the supremum over real time. -/
theorem shortRootClockDefect_mul_le (hm : 0 < m) (hs : 0 ≤ s) (hQ : Q.IsHermitian)
    (R A B : Matrix n n ℂ) :
    shortRootClockDefect m Q R (A * B) s ≤ ‖A‖ * shortRootClockDefect m Q R B s +
      shortRootClockDefect m Q R A s * ‖exteriorImaginaryHalf ((2*s) • Q) B‖ := by
  refine ciSup_le fun v => ?_
  rw [shortRootClock_mul]
  have ha := schattenEven_mul_left_le hm (heisenbergTime Q A v) (shortRootClock Q R B s v)
  have hb := schattenEven_mul_right_le hm (shortRootClock Q R A s v)
    (heisenbergTime Q (exteriorImaginaryHalf ((2*s) • Q) B) v)
  rw [norm_heisenbergTime_spectral _ _ hQ] at ha hb
  refine le_trans (mul_le_mul_of_nonneg_left
    ((schattenEven_add_le hm _ _).trans (add_le_add ha hb)) (Real.exp_pos _).le) ?_
  rw [mul_add, mul_left_comm _ ‖A‖, ← mul_assoc _ _ ‖exteriorImaginaryHalf _ _‖]
  exact add_le_add (mul_le_mul_of_nonneg_left (shortRootClock_le_defect hm hs hQ R B v)
    (norm_nonneg _)) (mul_le_mul_of_nonneg_right (shortRootClock_le_defect hm hs hQ R A v)
    (norm_nonneg _))

omit [Nonempty n] in
theorem schattenEven_smul (hm : 0 < m) (c : ℂ) (A : Matrix n n ℂ) :
    schattenEven m (c • A) = ‖c‖ * schattenEven m A := by
  have hn := schattenEven_nonneg m A
  apply pow_left_inj₀ (schattenEven_nonneg _ _) (by positivity)
    (Nat.mul_pos (by decide : 0 < 2) hm).ne' |>.mp
  rw [schattenEven_pow hm, mul_pow, schattenEven_pow hm, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, mul_comm (starRingEnd ℂ c),
    Complex.mul_conj, ← Complex.sq_norm, smul_pow, Matrix.trace_smul, smul_eq_mul,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, pow_mul]

omit [Nonempty n] in
theorem shortRootClockDefect_add_le (hm : 0 < m) (hs : 0 ≤ s) (hQ : Q.IsHermitian)
    (R A B : Matrix n n ℂ) :
    shortRootClockDefect m Q R (A + B) s ≤
      shortRootClockDefect m Q R A s + shortRootClockDefect m Q R B s := by
  refine ciSup_le fun v => ?_
  have he : shortRootClock Q R (A+B) s v =
      shortRootClock Q R A s v + shortRootClock Q R B s v := by
    simp only [shortRootClock, heisenbergTime, exteriorImaginaryHalf, add_mul, mul_add]
    abel
  rw [he]
  refine (mul_le_mul_of_nonneg_left (schattenEven_add_le hm _ _) (Real.exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (shortRootClock_le_defect hm hs hQ R A v)
    (shortRootClock_le_defect hm hs hQ R B v)

omit [Nonempty n] in
theorem shortRootClockDefect_smul_le (hm : 0 < m) (hs : 0 ≤ s) (hQ : Q.IsHermitian)
    (R A : Matrix n n ℂ) (c : ℂ) :
    shortRootClockDefect m Q R (c • A) s ≤ ‖c‖ * shortRootClockDefect m Q R A s := by
  refine ciSup_le fun v => ?_
  have he : shortRootClock Q R (c • A) s v = c • shortRootClock Q R A s v := by
    simp only [shortRootClock, heisenbergTime, exteriorImaginaryHalf,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [he, schattenEven_smul hm, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (shortRootClock_le_defect hm hs hQ R A v) (norm_nonneg _)

omit [Nonempty n] in
theorem shortRootClock_time (Q R A : Matrix n n ℂ) (s u v : ℝ) :
    shortRootClock Q R (heisenbergTime Q A u) s v = shortRootClock Q R A s (v+u) := by
  have he (B : Matrix n n ℂ) :
      heisenbergTime Q (heisenbergTime Q B u) v = heisenbergTime Q B (v+u) := by
    simp only [heisenbergTime, Complex.ofReal_add, mul_add, exterior_exp_smul_add]
    rw [← exterior_exp_smul_add Q (-Complex.I * (v : ℂ)), add_comm (-Complex.I * (v : ℂ)),
      exterior_exp_smul_add]
    simp only [mul_assoc]
  rw [shortRootClock, shortRootClock, shortRoot_shift_time, he, he]

omit [Nonempty n] in
theorem shortRootClockDefect_time_le (hm : 0 < m) (hs : 0 ≤ s) (hQ : Q.IsHermitian)
    (R A : Matrix n n ℂ) (u : ℝ) :
    shortRootClockDefect m Q R (heisenbergTime Q A u) s ≤
      Real.exp (2 * Real.pi * s * |u|) * shortRootClockDefect m Q R A s := by
  refine ciSup_le fun v => ?_
  rw [shortRootClock_time]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (shortRootClock_le_defect hm hs hQ R A (v+u)) (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (schattenEven_nonneg _ _)
  have ht := mul_le_mul_of_nonneg_left (abs_add_le v u)
    (show 0 ≤ 2 * Real.pi * s by positivity)
  linarith

end TFIMCKG
