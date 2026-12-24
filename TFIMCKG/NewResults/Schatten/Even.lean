module

public import TFIMCKG.DisorderedTracePowerMatrix
public import TFIMCKG.EntropyKlein

/-! Even Schatten norms and Hilbert–Schmidt products. The two positive
matrices in the estimate may have different spectral resolutions. -/

@[expose] public noncomputable section

namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Unnormalized Schatten norm of order 2m, used for positive m. -/
def schattenEven (m : ℕ) (D : Matrix n n ℂ) : ℝ :=
  ((Dᴴ * D)^m).trace.re ^ ((2 * (m : ℝ))⁻¹)

theorem schattenEven_moment_nonneg (m : ℕ) (D : Matrix n n ℂ) :
    0 ≤ ((Dᴴ * D)^m).trace.re := by
  have h := Matrix.posSemidef_conjTranspose_mul_self D
  rw [disorderedTracePower_spectrum _ h.isHermitian]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (h.eigenvalues_nonneg i) m

theorem schattenEven_pow {m : ℕ} (hm : 0 < m) (D : Matrix n n ℂ) :
    schattenEven m D ^ (2*m) = ((Dᴴ * D)^m).trace.re := by
  unfold schattenEven
  rw [← Real.rpow_natCast, ← Real.rpow_mul (schattenEven_moment_nonneg m D)]
  push_cast
  rw [inv_mul_cancel₀ (by positivity), Real.rpow_one]

/-- Squared entries of the middle matrix in the left and right eigenbases
give nonnegative coefficients, including for complex middle matrices. -/
private theorem trace_mixed_pow {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (D : Matrix n n ℂ) (i j : ℕ) :
    (A^i * D * B^j * Dᴴ).trace.re =
      ∑ u, ∑ v, (hA.eigenvalues u ^ i * hB.eigenvalues v ^ j) *
        ‖(((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * D *
          hB.eigenvectorUnitary) u v)‖ ^ 2 := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  let V : Matrix n n ℂ := hB.eigenvectorUnitary
  let Z := Uᴴ * D * V
  let F := Matrix.diagonal (fun u => (↑(hA.eigenvalues u ^ i) : ℂ))
  let G := Matrix.diagonal (fun v => (↑(hB.eigenvalues v ^ j) : ℂ))
  rw [← cfc_pow_id (R := ℝ) A i hA.isSelfAdjoint,
    ← cfc_pow_id (R := ℝ) B j hB.isSelfAdjoint, hA.cfc_eq, hB.cfc_eq,
    Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
  change ((U * F * Uᴴ) * D * (V * G * Vᴴ) * Dᴴ).trace.re = _
  have h : ((U * F * Uᴴ) * D * (V * G * Vᴴ) * Dᴴ).trace =
      (F * Z * G * Zᴴ).trace := by
    simp only [Z, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
    rw [Matrix.trace_mul_comm U]
    simp only [mul_assoc]
  rw [h, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only [F, G]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  change (((↑(hA.eigenvalues u ^ i) : ℂ) * Z u v) * ↑(hB.eigenvalues v ^ j) *
    (starRingEnd ℂ) (Z u v)).re = _ * ‖Z u v‖ ^ 2
  rw [mul_right_comm (↑(hA.eigenvalues u ^ i) : ℂ), mul_assoc _ (Z u v),
    Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem mixed_scalar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : ℕ) :
    a ^ i * b ^ j ≤ a ^ (i+j) + b ^ (i+j) := by
  rcases le_total a b with h | h
  · exact le_add_of_nonneg_of_le (by positivity)
      (by rw [pow_add]; gcongr)
  · exact le_add_of_le_of_nonneg (by rw [pow_add]; gcongr) (by positivity)

theorem trace_mixed_pow_le {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (D : Matrix n n ℂ) (i j : ℕ) :
    (A^i * D * B^j * Dᴴ).trace.re ≤
      (A^(i+j) * (D * Dᴴ)).trace.re + (B^(i+j) * (Dᴴ * D)).trace.re := by
  have ht := trace_mixed_pow hA.isHermitian hB.isHermitian D
  have h₁ := ht (i+j) 0
  have h₂ := ht 0 (i+j)
  simp only [pow_zero, mul_one, one_mul, mul_assoc] at h₁ h₂
  rw [Matrix.trace_mul_comm D, mul_assoc] at h₂
  rw [ht, h₁, h₂, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← add_mul, mul_assoc _ D]
  exact mul_le_mul_of_nonneg_right
    (mixed_scalar (hA.eigenvalues_nonneg u) (hB.eigenvalues_nonneg v) _ _) (sq_nonneg _)

private theorem trace_pow_young {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (k : ℕ) :
    (A^k * B).trace.re ≤ (A^(k+1)).trace.re + (B^(k+1)).trace.re := by
  simpa only [Matrix.conjTranspose_one, mul_one, pow_one] using
    trace_mixed_pow_le hA hB 1 k 1

theorem trace_pow_young_scaled {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (k : ℕ) {E : ℝ} (he : 0 < E)
    (hb : (B^(k+1)).trace.re ≤ E^(2*(k+1))) :
    (A^k * B).trace.re ≤ E^2 * ((A^(k+1)).trace.re + 1) := by
  have h := trace_pow_young hA (hB.smul (show 0 ≤ (E^2)⁻¹ by positivity)) k
  rw [smul_pow, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    Complex.real_smul, Complex.real_smul, Complex.mul_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im,
    zero_mul, zero_mul, sub_zero, sub_zero, inv_pow, inv_mul_le_iff₀ (by positivity)] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (sq_nonneg _))
  rw [inv_mul_le_iff₀ (by positivity), mul_one, ← pow_mul]
  exact hb

theorem schattenEven_moment_le {m : ℕ} (hm : 0 < m) (D : Matrix n n ℂ)
    {M : ℝ} (hd : schattenEven m D ≤ M) :
    ((Dᴴ * D)^m).trace.re ≤ M ^ (2*m) := by
  rw [← schattenEven_pow hm]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (schattenEven_moment_nonneg _ _) _) hd _

theorem schattenEven_moment_flip (D : Matrix n n ℂ) (m : ℕ) :
    ((D * Dᴴ)^m).trace.re = ((Dᴴ * D)^m).trace.re := by
  cases m with
  | zero => simp
  | succ k =>
    rw [pow_succ, ← mul_assoc, mul_pow_mul, Matrix.trace_mul_comm, ← mul_assoc, ← pow_succ']

open Filter Topology in
theorem trace_pow_young_bound {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (k : ℕ) {E : ℝ} (he : 0 ≤ E)
    (hb : (B^(k+1)).trace.re ≤ E^(2*(k+1))) :
    (A^k * B).trace.re ≤ E^2 * ((A^(k+1)).trace.re + 1) := by
  have ht : Tendsto (fun x : ℝ => x^2 * ((A^(k+1)).trace.re + 1)) (𝓝[>] E)
      (𝓝 (E^2 * ((A^(k+1)).trace.re + 1))) :=
    ((continuous_id.pow 2).mul continuous_const).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h : E < x := hx
  exact trace_pow_young_scaled hA hB k (he.trans_lt h)
    (hb.trans (pow_le_pow_left₀ he h.le _))

end TFIMCKG
