module

public import TFIMCKG.GaussianAnalysis
public import Mathlib.Data.Matrix.Basis

/-! Spectral evaluation of the time-domain Gaussian CKG jump. -/
@[expose] public noncomputable section

namespace TFIMCKG

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Finite-dimensional spectral expansion of a scalar multiple of the Hamiltonian exponential. -/
theorem exp_smul_spectral {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (c : ℂ) :
    NormedSpace.exp (c • Q) =
      (hQ.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => Complex.exp (c * (hQ.eigenvalues i : ℂ))) *
        (hQ.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hQ.eigenvalues i : ℂ))
  let u := Unitary.toUnits hQ.eigenvectorUnitary
  have hdiag : Q = (u : Matrix n n ℂ) * D * (↑u⁻¹ : Matrix n n ℂ) :=
    hQ.spectral_theorem
  have heq : c • Q = (u : Matrix n n ℂ) * (c • D) * (↑u⁻¹ : Matrix n n ℂ) := by
    conv_lhs => rw [hdiag]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [heq, Matrix.exp_units_conj u (c • D)]
  dsimp only [D]
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  rfl

/-- Exact Heisenberg evolution multiplies each energy-basis matrix entry by
the phase of its Bohr difference, including entries in degenerate eigenspaces. -/
theorem heisenbergTime_eq_bohrMultiplier {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (t : ℝ) :
    heisenbergTime Q S t = bohrMultiplier hQ
      (fun ω => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) S := by
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let B := Uᴴ * S * U
  let d₁ (i : n) := Complex.exp (Complex.I * (t : ℂ) * (hQ.eigenvalues i : ℂ))
  let d₂ (j : n) := Complex.exp (-Complex.I * (t : ℂ) * (hQ.eigenvalues j : ℂ))
  have hentry : Matrix.diagonal d₁ * B * Matrix.diagonal d₂ =
      Matrix.of (fun i j => Complex.exp (Complex.I *
        ((hQ.eigenvalues i - hQ.eigenvalues j : ℝ) : ℂ) * (t : ℂ)) * B i j) := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, d₁, d₂]
    rw [mul_right_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  simp only [heisenbergTime, exp_smul_spectral hQ]
  change U * Matrix.diagonal d₁ * Uᴴ * S * (U * Matrix.diagonal d₂ * Uᴴ) = U * _ * Uᴴ
  change _ = U * (Matrix.of _) * Uᴴ
  rw [← hentry]
  dsimp only [B]
  simp only [mul_assoc]

/-- The part of a proposal corresponding to one ordered pair of energy eigenvectors. -/
def bohrEntry {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (S : Matrix n n ℂ)
    (i j : n) : Matrix n n ℂ :=
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  U * Matrix.single i j ((Uᴴ * S * U) i j) * Uᴴ

theorem bohrMultiplier_eq_sum {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (f : ℝ → ℂ) (S : Matrix n n ℂ) :
    bohrMultiplier hQ f S = ∑ i, ∑ j,
      f (hQ.eigenvalues i - hQ.eigenvalues j) • bohrEntry hQ S i j := by
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let B := Uᴴ * S * U
  change U * (Matrix.of fun i j => f (hQ.eigenvalues i - hQ.eigenvalues j) * B i j) * Uᴴ = _
  rw [← Matrix.sum_sum_single]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change U * Matrix.single i j (_ * B i j) * Uᴴ = _ • (U * Matrix.single i j (B i j) * Uᴴ)
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul]

omit [DecidableEq n] in
private theorem integral_expansion {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (E : n → n → V) (f : n → n → ℝ → ℂ)
    (hf : ∀ i j, Integrable (f i j)) :
    ∫ t : ℝ, ∑ i, ∑ j, f i j t • E i j =
      ∑ i, ∑ j, (∫ t : ℝ, f i j t) • E i j := by
  have he (i j : n) : Integrable (fun t => f i j t • E i j) :=
    (hf i j).smul_const _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => he i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => he i j)]
  simp_rw [integral_smul_const]

/-- The literal matrix-valued Bochner integral in the Gaussian proposal equals
the Gaussian multiplier of the Bohr difference for every finite Hermitian Hamiltonian. -/
theorem gaussianJump_eq_bohrMultiplier {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (S : Matrix n n ℂ) (z : ℝ) :
    gaussianJump Q S z = bohrMultiplier hQ (fun ω =>
      (gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ) *
        (Real.exp (-((ω-z)^2)/4) : ℂ)) S := by
  let g (ω t : ℝ) := Complex.exp (-((t : ℂ)^2) + Complex.I * (ω : ℂ) * (t : ℂ))
  let w (i j : n) : ℝ := hQ.eigenvalues i - hQ.eigenvalues j
  let E (i j : n) := bohrEntry hQ S i j
  have hg (ω : ℝ) : Integrable (g ω) := by
    simpa [g] using (integrable_cexp_quadratic' (b := (-1 : ℂ)) (by norm_num)
      (Complex.I * (ω : ℂ)) 0)
  have hid (t : ℝ) :
      ((gaussianNormalization : ℂ) *
        Complex.exp (-((t : ℂ)^2) - Complex.I * (z : ℂ) * (t : ℂ))) • heisenbergTime Q S t =
      ∑ i, ∑ j, ((gaussianNormalization : ℂ) * g (w i j-z) t) • E i j := by
    rw [heisenbergTime_eq_bohrMultiplier hQ, bohrMultiplier_eq_sum]
    simp only [Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [E]
    congr 1
    rw [mul_assoc, ← Complex.exp_add]
    dsimp [g, w]
    push_cast
    ring_nf
  simp only [gaussianJump, hid]
  rw [integral_expansion E (fun i j t => (gaussianNormalization : ℂ) * g (w i j - z) t)
    (fun i j => (hg _).const_mul _)]
  simp_rw [integral_const_mul]
  have htransform (ω : ℝ) : (∫ t : ℝ, g ω t) = (Real.sqrt Real.pi : ℂ) *
      (Real.exp (-(ω^2)/4) : ℂ) := gaussian_fourier_integral ω
  simp only [htransform, bohrMultiplier_eq_sum, E, w, mul_assoc]

end TFIMCKG
