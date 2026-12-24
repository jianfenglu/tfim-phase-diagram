module

public import TFIMCKG.GaussianBohr

/-! Modular reversal of the literal weighted Gaussian CKG jump. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Taking the adjoint conjugates the filter and reverses the frequency. -/
theorem bohrMultiplier_conjTranspose {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (f : ℝ → ℂ) (S : Matrix n n ℂ) :
    (bohrMultiplier hQ f S)ᴴ = bohrMultiplier hQ (fun ω => star (f (-ω))) Sᴴ := by
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let B := Uᴴ * S * U
  let D := Matrix.of fun i j => f (hQ.eigenvalues i - hQ.eigenvalues j) * B i j
  change (U * D * Uᴴ)ᴴ = U * _ * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← mul_assoc]
  congr 2
  ext i j
  have hB : Bᴴ = Uᴴ * Sᴴ * U := by simp [B, Matrix.conjTranspose_mul, mul_assoc]
  change star (f (hQ.eigenvalues j - hQ.eigenvalues i) * B j i) =
    star (f (-(hQ.eigenvalues i - hQ.eigenvalues j))) * (Uᴴ * Sᴴ * U) i j
  rw [star_mul, neg_sub, ← hB]
  exact mul_comm _ _

/-- The Gaussian jump for an arbitrary proposal has the opposite-frequency
jump of the adjoint proposal as its adjoint. -/
theorem gaussianJump_conjTranspose {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (z : ℝ) :
    (gaussianJump Q S z)ᴴ = gaussianJump Q Sᴴ (-z) := by
  rw [gaussianJump_eq_bohrMultiplier hQ, bohrMultiplier_conjTranspose,
    gaussianJump_eq_bohrMultiplier hQ]
  congr 1
  funext ω
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]
  rw [show -ω - z = -(ω - -z) by ring, neg_sq, Complex.ofReal_mul]

/-- Modular conjugation multiplies a Bohr filter by the corresponding exponential. -/
theorem exp_mul_bohrMultiplier_mul_exp {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (c : ℝ) (f : ℝ → ℂ) (S : Matrix n n ℂ) :
    NormedSpace.exp ((c : ℂ) • Q) * bohrMultiplier hQ f S *
      NormedSpace.exp ((↑(-c) : ℂ) • Q) =
        bohrMultiplier hQ (fun ω => (Real.exp (c * ω) : ℂ) * f ω) S := by
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let B := Uᴴ * S * U
  let d₁ (i : n) := Complex.exp ((c : ℂ) * (hQ.eigenvalues i : ℂ))
  let d₂ (j : n) := Complex.exp ((↑(-c) : ℂ) * (hQ.eigenvalues j : ℂ))
  let D := Matrix.of fun i j => f (hQ.eigenvalues i - hQ.eigenvalues j) * B i j
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have hentry : Matrix.diagonal d₁ * D * Matrix.diagonal d₂ =
      Matrix.of (fun i j =>
        ((Real.exp (c * (hQ.eigenvalues i - hQ.eigenvalues j)) : ℂ) *
          f (hQ.eigenvalues i - hQ.eigenvalues j)) * B i j) := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, d₁, d₂, D]
    rw [mul_right_comm, ← Complex.exp_add, Complex.ofReal_exp]
    push_cast
    rw [show (c : ℂ) * (hQ.eigenvalues i : ℂ) + -(c : ℂ) * (hQ.eigenvalues j : ℂ) =
      (c : ℂ) * ((hQ.eigenvalues i : ℂ) - (hQ.eigenvalues j : ℂ)) by ring]
    ring
  simp only [exp_smul_spectral hQ]
  change U * Matrix.diagonal d₁ * Uᴴ * (U * D * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
    U * _ * Uᴴ
  rw [← hentry]
  simp only [← mul_assoc Uᴴ U, mul_assoc, hu, one_mul]

/-- Real scalar multiples commute with the Bohr multiplier's filter. -/
theorem real_smul_bohrMultiplier {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (c : ℝ) (f : ℝ → ℂ) (S : Matrix n n ℂ) :
    c • bohrMultiplier hQ f S = bohrMultiplier hQ (fun ω => (c : ℂ) * f ω) S := by
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let B := Uᴴ * S * U
  change c • (U * Matrix.of (fun i j => f (hQ.eigenvalues i - hQ.eigenvalues j) * B i j) * Uᴴ)
    = U * _ * Uᴴ
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  simp only [Matrix.smul_apply, Matrix.of_apply, Complex.real_smul, mul_assoc, B]
  rfl

/-- The modular reversal of a jump with Hermitian proposal shifts the reflected
frequency by one. The coefficient uses the original unweighted jump. -/
theorem gaussianJump_modular_reverse {Q S : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hS : S.IsHermitian) (z : ℝ) :
    NormedSpace.exp ((-1 / 2 : ℂ) • Q) * (gaussianJump Q S z)ᴴ *
      NormedSpace.exp ((1 / 2 : ℂ) • Q) =
        Real.exp (z / 2 + 1 / 4) • gaussianJump Q S (-z - 1) := by
  rw [gaussianJump_conjTranspose hQ S z, hS.eq, gaussianJump_eq_bohrMultiplier hQ,
    gaussianJump_eq_bohrMultiplier hQ]
  let f (ω : ℝ) := (gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ) *
    (Real.exp (-((ω - -z)^2) / 4) : ℂ)
  have hex := exp_mul_bohrMultiplier_mul_exp hQ (-1 / 2) f S
  have hcp : ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) := by norm_num
  have hcp' : ((↑(-( -1 / 2 : ℝ)) : ℂ)) = (1 / 2 : ℂ) := by norm_num
  rw [hcp, hcp'] at hex
  rw [hex, real_smul_bohrMultiplier]
  congr 1
  funext ω
  have h : Real.exp ((-1 / 2) * ω) * Real.exp (-((ω - -z)^2) / 4) =
      Real.exp (z / 2 + 1 / 4) * Real.exp (-((ω - (-z - 1))^2) / 4) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = (((Real.exp ((-1 / 2) * ω) * Real.exp (-((ω - -z)^2) / 4) : ℝ) : ℂ) *
        (gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ)) := by dsimp [f]; push_cast; ring
    _ = _ := by rw [h]; push_cast; ring

/-- The detailed-balance reflection absorbs the modular coefficient exactly
into the square root of the Gaussian transition weight. -/
theorem gaussianWeight_sqrt_reflection (z : ℝ) :
    Real.sqrt (gaussianWeight z) * Real.exp (z / 2 + 1 / 4) =
      Real.sqrt (gaussianWeight (-z - 1)) := by
  unfold gaussianWeight
  simp_rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Modular reversal for the actual weighted jump. The map on the frequency
parameter is the measure-preserving involution z ↦ -z - 1. -/
theorem gaussianJump_weighted_modular_reverse {Q S : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (hS : S.IsHermitian) (z : ℝ) :
    NormedSpace.exp ((-1 / 2 : ℂ) • Q) *
        (Real.sqrt (gaussianWeight z) • gaussianJump Q S z)ᴴ *
        NormedSpace.exp ((1 / 2 : ℂ) • Q) =
      Real.sqrt (gaussianWeight (-z - 1)) • gaussianJump Q S (-z - 1) := by
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul,
    gaussianJump_modular_reverse hQ hS, smul_smul, gaussianWeight_sqrt_reflection]

end TFIMCKG
