module

public import TFIMCKG.NewResults.Schatten.Even
public import TFIMCKG.GaussianCutOperatorNorm

/-! The whole-square power estimate in Appendix L. Normality is only used
for powers of each individual factor. The two factors need not commute. -/

public section

namespace TFIMCKG
open scoped Matrix ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem norm_sandwich_sq {X Y : Matrix n n ℂ}
    (hX : Commute Xᴴ X) (hY : Commute Y Yᴴ) (D : Matrix n n ℂ) (i j : ℕ) :
    ‖gaussianVectorizeEquiv n (X^i * D * Y^j)‖^2 =
      ((Xᴴ * X)^i * D * (Y * Yᴴ)^j * Dᴴ).trace.re := by
  rw [gaussianVectorize_norm_sq, ← Complex.ofReal_re (gaussianHSNormSq _),
    ← trace_conjTranspose_mul_eq_gaussianHSNormSq, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, Matrix.conjTranspose_pow,
    hX.mul_pow, hY.mul_pow]
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm (Yᴴ ^ j), mul_assoc Dᴴ, Matrix.trace_mul_comm Dᴴ]
  simp only [mul_assoc]

private theorem power_term_bound {X Y : Matrix n n ℂ}
    (hX : Commute Xᴴ X) (hY : Commute Y Yᴴ) (D : Matrix n n ℂ)
    (i j k : ℕ) (hij : i+j = k) {E M : ℝ} (he : 0 ≤ E) (hm : 1 ≤ M)
    (hx : schattenEven (k+1) X ≤ M) (hy : schattenEven (k+1) Y ≤ M)
    (hd : schattenEven (k+1) D ≤ E) :
    ‖gaussianVectorizeEquiv n (X^i * D * Y^j)‖ ≤ 2 * M^(k+1) * E := by
  have hA := Matrix.posSemidef_conjTranspose_mul_self X
  have hB := Matrix.posSemidef_self_mul_conjTranspose Y
  have hD := schattenEven_moment_le (Nat.succ_pos _) _ hd
  have hD' := (schattenEven_moment_flip D (k+1)).trans_le hD
  have hmix := trace_mixed_pow_le hA hB D i j
  rw [hij] at hmix
  have hsum := hmix.trans (add_le_add
    (trace_pow_young_bound hA (Matrix.posSemidef_self_mul_conjTranspose _) k he hD')
    (trace_pow_young_bound hB (Matrix.posSemidef_conjTranspose_mul_self _) k he hD))
  rw [schattenEven_moment_flip Y] at hsum
  have hx' := schattenEven_moment_le (Nat.succ_pos _) _ hx
  have hy' := schattenEven_moment_le (Nat.succ_pos _) _ hy
  have h1 := one_le_pow₀ hm (n := 2*(k+1))
  have h0 : 0 ≤ M := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sandwich_sq hX hY]
  refine hsum.trans ?_
  calc
    _ ≤ E^2 * (M^(2*(k+1)) + M^(2*(k+1))) +
        E^2 * (M^(2*(k+1)) + M^(2*(k+1))) := by gcongr
    _ = _ := by rw [mul_comm 2 (k+1), pow_mul]; ring

private theorem norm_sub_pow_le {X Y : Matrix n n ℂ} (i j : ℕ) (c : ℝ)
    (ht : ∀ a b : ℕ, a + b + 1 = i + j →
      ‖gaussianVectorizeEquiv n (X^a * (X-Y) * Y^b)‖ ≤ c) :
    ‖gaussianVectorizeEquiv n (X^i * Y^j - Y^(i+j))‖ ≤ (i : ℝ) * c := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    have h := ih (j+1) (fun a b hab => ht a b (by omega))
    have ht' := ht i j (by omega)
    have hid : X^(i+1) * Y^j - Y^(i+1+j) =
        X^i * Y^(j+1) - Y^(i+(j+1)) + X^i * (X-Y) * Y^j := by
      rw [show i+1+j = i+(j+1) by omega, pow_succ X, pow_succ' Y j,
        mul_sub, sub_mul, mul_assoc _ Y]
      abel
    rw [hid, map_add, Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add h ht')

/-- Dimension-free power estimate for p = 2m, m ≥ 1. A common envelope
M ≥ 1 suffices for both p-norms. E can be zero. -/
theorem schattenEven_pow_difference {X Y : Matrix n n ℂ}
    (hX : Commute Xᴴ X) (hY : Commute Y Yᴴ) {m : ℕ} (hm : 0 < m)
    {E M : ℝ} (he : 0 ≤ E) (hM : 1 ≤ M)
    (hx : schattenEven m X ≤ M) (hy : schattenEven m Y ≤ M)
    (hd : schattenEven m (X-Y) ≤ E) :
    ‖gaussianVectorizeEquiv n (X^m - Y^m)‖ ≤ (m : ℝ) * (2 * M^m * E) := by
  suffices h : ∀ a b : ℕ, a+b+1 = m+0 →
      ‖gaussianVectorizeEquiv n (X^a * (X-Y) * Y^b)‖ ≤ 2 * M^m * E by
    simpa only [pow_zero, mul_one, add_zero] using norm_sub_pow_le m 0 _ h
  intro a b hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact power_term_bound hX hY _ a b k (by omega) he hM hx hy hd

end TFIMCKG
