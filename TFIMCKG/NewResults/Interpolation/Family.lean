module

public import TFIMCKG.NewResults.Interpolation.Strip
public import TFIMCKG.NewResults.ShortRoot.Local
public import TFIMCKG.ExteriorRegionalStripBound

/-! The Gaussian-damped family of L.2.2, with the physical Hamiltonian
and the log of the test state kept distinct. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Complex.HadamardThreeLines
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContinuousFunctionalCalculus

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- P(z) B − exp(−zD)B P(z), with P(z) = exp(zH) and H = log ρ in the
application. Multiplication by exp(z²) damps both vertical boundaries. -/
def shortRootFamily (Q H B : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  Complex.exp (z^2) • (regionalExpo H z * B -
    (regionalExpo Q (-z) * B * regionalExpo Q z) * regionalExpo H z)

omit [Nonempty n] in
theorem shortRootFamily_differentiable (Q H B : Matrix n n ℂ) :
    Differentiable ℂ (shortRootFamily Q H B) := by
  have hd (A : Matrix n n ℂ) : Differentiable ℂ (regionalExpo A) :=
    fun z => (hasDerivAt_exp_smul_const A z).differentiableAt
  unfold shortRootFamily
  exact (differentiable_id.pow 2).cexp.smul (((hd H).mul_const B).sub
    ((((hd Q).comp differentiable_id.neg).mul_const B).mul (hd Q) |>.mul (hd H)))

private theorem shortRoot_damping (z : ℂ) (c : ℝ) (hc : |z.re| ≤ c) :
    ‖Complex.exp (z^2)‖ ≤ Real.exp (c^2) := by
  rw [Complex.norm_exp, Real.exp_le_exp, sq, Complex.mul_re]
  nlinarith [sq_nonneg z.im, sq_abs z.re,
    pow_le_pow_left₀ (abs_nonneg z.re) hc 2]

theorem shortRootFamily_left {Q H : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hH : H.IsHermitian) (B : Matrix n n ℂ) (z : ℂ) (hz : z.re = 0) :
    ‖shortRootFamily Q H B z‖ ≤ 2 * ‖B‖ := by
  have he : ‖Complex.exp (z^2)‖ ≤ 1 := by
    simpa using shortRoot_damping z 0 (by simp [hz])
  have hq := exterior_regional_expo_unitary_of_re_zero Q hQ z hz
  have hq' := exterior_regional_expo_unitary_of_re_zero Q hQ (-z) (by simp [hz])
  have hh := exterior_regional_expo_unitary_of_re_zero H hH z hz
  rw [shortRootFamily, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) he).trans ((norm_sub_le _ _).trans ?_)
  rw [CStarRing.norm_mem_unitary_mul _ hh, CStarRing.norm_mul_mem_unitary _ hh,
    CStarRing.norm_mul_mem_unitary _ hq, CStarRing.norm_mem_unitary_mul _ hq', two_mul]

theorem shortRootFamily_bounded {Q H : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hH : H.IsHermitian) (B : Matrix n n ℂ) :
    ∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 (1/2), ‖shortRootFamily Q H B z‖ ≤ M := by
  let E (A : Matrix n n ℂ) := Real.exp (1/2 * ‖A‖)
  have hp (A : Matrix n n ℂ) : 0 ≤ E A := (Real.exp_pos _).le
  refine ⟨Real.exp ((1/2:ℝ)^2) * (E H * ‖B‖ + E Q * ‖B‖ * E Q * E H), ?_⟩
  intro z hz
  have ha : |z.re| ≤ 1/2 := by rw [abs_of_nonneg hz.1]; exact hz.2
  have hb : |(-z).re| ≤ 1/2 := by simpa only [Complex.neg_re, abs_neg] using ha
  have he : ‖regionalExpo H z‖ ≤ E H := exterior_regional_norm_exp_of_re_bound H hH z _ ha
  have hf : ‖regionalExpo Q z‖ ≤ E Q := exterior_regional_norm_exp_of_re_bound Q hQ z _ ha
  have hg : ‖regionalExpo Q (-z)‖ ≤ E Q :=
    exterior_regional_norm_exp_of_re_bound Q hQ (-z) _ hb
  rw [shortRootFamily, norm_smul]
  refine mul_le_mul (shortRoot_damping z _ ha) ((norm_sub_le _ _).trans
    (add_le_add ?_ ?_)) (norm_nonneg _) (Real.exp_pos _).le
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  · refine (norm_mul_le _ _).trans (mul_le_mul ?_ he (norm_nonneg _)
      (mul_nonneg (mul_nonneg (hp Q) (norm_nonneg _)) (hp Q)))
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ hf (norm_nonneg _)
      (mul_nonneg (hp Q) (norm_nonneg _)))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))

omit [Nonempty n] in
theorem shortRoot_exp_log (r : FaithfulDensityMatrix n) (s : ℝ) :
    regionalExpo (matrixLog r.matrix r.posDef) s = r.matrix ^ s := by
  rw [regionalExpo, exteriorModular_exp_log,
    CFC.rpow_eq_cfc_real r.posDef.posSemidef.nonneg, r.posDef.isHermitian.cfc_eq]
  have he (i : n) : Complex.exp ((s : ℂ) * Real.log (exteriorEigenvalues r i)) =
      ((exteriorEigenvalues r i ^ s : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos (exteriorEigenvalues_pos r i), Complex.ofReal_exp,
      Complex.ofReal_mul, mul_comm]
  simp_rw [he]
  rfl

theorem shortRoot_shift_cancel (Q A : Matrix n n ℂ) (s v : ℝ) :
    regionalExpo Q (-(s : ℂ)) * heisenbergTime Q (exteriorImaginaryHalf ((2*s) • Q) A) v *
      regionalExpo Q s = heisenbergTime Q A v := by
  rw [← shortRoot_shift_time, shortRoot_shift_eq, gaussianModularAt, Complex.ofReal_neg]
  change regionalExpo Q (-(s : ℂ)) *
      (regionalExpo Q s * heisenbergTime Q A v * regionalExpo Q (-(s : ℂ))) *
      regionalExpo Q s = _
  rw [← mul_assoc, ← mul_assoc, exterior_regional_expo_add, neg_add_cancel,
    mul_assoc, exterior_regional_expo_add, neg_add_cancel]
  simp [regionalExpo]

theorem shortRootFamily_at (r : FaithfulDensityMatrix n)
    (Q A : Matrix n n ℂ) (s v : ℝ) :
    let B := heisenbergTime Q (exteriorImaginaryHalf ((2*s) • Q) A) v
    shortRootFamily Q (matrixLog r.matrix r.posDef) B s =
      Complex.exp ((s : ℂ)^2) • -shortRootClock Q (r.matrix ^ s) A s v := by
  dsimp only
  rw [shortRootFamily, shortRoot_exp_log, shortRoot_shift_cancel, shortRootClock, neg_sub]

/-- At each real translate the only missing analytic estimate is the
upper boundary in Hilbert–Schmidt norm. -/
theorem shortRootFamily_interpolate_of_inputs {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (r : FaithfulDensityMatrix n) (A : Matrix n n ℂ) (v : ℝ)
    {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 ≤ b) :
    let s := (2 * (m : ℝ))⁻¹
    let T := exteriorImaginaryHalf ((2*s) • Q) A
    let B := heisenbergTime Q T v
    let F := shortRootFamily Q (matrixLog r.matrix r.posDef) B
    (∀ z : ℂ, z.re = 1/2 → ‖gaussianVectorizeEquiv n (F z)‖ ≤ b) →
    schattenEven m (shortRootClock Q (r.matrix ^ s) A s v) ≤
      (2 * ‖T‖) ^ (1 - 2*s) * b ^ (2*s) := by
  intro s T B F htop
  have hH := matrixLog_isHermitian r.matrix r.posDef
  have hl (z : ℂ) (hz : z.re = 0) : ‖F z‖ ≤ 2 * ‖T‖ := by
    have h := shortRootFamily_left hQ hH B z hz
    rw [show ‖B‖ = ‖T‖ from norm_heisenbergTime_spectral Q T hQ v] at h
    exact h
  have h := schattenEven_three_lines F
    ((shortRootFamily_differentiable _ _ _).differentiableOn.diffContOnCl)
    (shortRootFamily_bounded hQ hH B) (by positivity) hb hl htop hm
  change schattenEven m (F s) ≤ _ at h
  have he : F s = Complex.exp ((s : ℂ)^2) • -shortRootClock Q (r.matrix ^ s) A s v :=
    shortRootFamily_at r Q A s v
  rw [he, schattenEven_smul hm, schattenEven_neg, Complex.norm_exp,
    ← Complex.ofReal_pow, Complex.ofReal_re] at h
  exact (le_mul_of_one_le_left (schattenEven_nonneg _ _)
    (Real.one_le_exp_iff.mpr (sq_nonneg s))).trans h

private theorem shortRoot_cancel_weight {q b : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ b) (a s v : ℝ) :
    Real.exp (-(2 * Real.pi * s) * |v|) *
      (a * (b * Real.exp (Real.pi * |v|) * Real.sqrt q) ^ (2*s)) =
        a * b ^ (2*s) * q ^ s := by
  rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.mul_rpow hb (Real.exp_pos _).le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hq, show 1/(2:ℝ) * (2*s) = s by ring, ← Real.exp_mul]
  have he : Real.exp (-(2 * Real.pi * s) * |v|) * Real.exp (Real.pi * |v| * (2*s)) = 1 := by
    rw [← Real.exp_add, show -(2 * Real.pi * s) * |v| + Real.pi * |v| * (2*s) = 0 by ring,
      Real.exp_zero]
  calc
    _ = (Real.exp (-(2 * Real.pi * s) * |v|) * Real.exp (Real.pi * |v| * (2*s))) *
        (a * b ^ (2*s) * q ^ s) := by ring
    _ = _ := by rw [he, one_mul]

/-- The top boundary cost grows like exp(π|v|). After interpolation,
the exact clock penalty cancels this factor for all v at once. -/
theorem shortRootFamily_defect_of_inputs {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (r : FaithfulDensityMatrix n) (A : Matrix n n ℂ) {m : ℕ} (hm : 0 < m)
    {a b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) :
    let s := (2 * (m : ℝ))⁻¹
    let T := exteriorImaginaryHalf ((2*s) • Q) A
    ‖T‖ ≤ a →
    (∀ (v : ℝ) (z : ℂ), z.re = 1/2 →
      ‖gaussianVectorizeEquiv n
        (shortRootFamily Q (matrixLog r.matrix r.posDef) (heisenbergTime Q T v) z)‖ ≤
        b * Real.exp (Real.pi * |v|) * Real.sqrt q) →
    shortRootClockDefect m Q (r.matrix ^ s) A s ≤ (2*a) ^ (1-2*s) * b ^ (2*s) * q ^ s := by
  intro s T hT htop
  have hs : s ≤ 1/2 := by
    rw [show s = 1 / (2 * (m : ℝ)) by exact (one_div _).symm]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 2*m))
  refine ciSup_le fun v => ?_
  have h := shortRootFamily_interpolate_of_inputs hQ r A v hm
    (show 0 ≤ b * Real.exp (Real.pi * |v|) * Real.sqrt q by positivity) (htop v)
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [shortRoot_cancel_weight hq hb]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg hb _)) (Real.rpow_nonneg hq _)
  exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hT (by norm_num))
    (by change 0 ≤ 1 - 2*s; linarith)

end TFIMCKG
