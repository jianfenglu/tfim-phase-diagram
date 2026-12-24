module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Positivity of finite column transfers

For the transfer in Appendix I.1 (p. 107, L4526), the time slots and transverse
sites form the feature index. The Schur product theorem supplies the Gram
matrices of the tensor powers in the exponential series.
-/

public section

namespace TFIMCKG

open scoped Matrix MatrixOrder

variable {α ι : Type*} [Finite α]

/-- The exponential applied entrywise preserves positive semidefiniteness. -/
theorem posSemidef_map_exp {A : Matrix α α ℝ} (hA : A.PosSemidef) :
    (A.map Real.exp).PosSemidef := by
  have hp (n : ℕ) : (A.map (· ^ n)).PosSemidef := by
    induction n with
    | zero =>
      have hone := Matrix.posSemidef_vecMulVec_self_star (fun _ : α => (1 : ℝ))
      convert hone using 1
      ext i j
      simp only [Matrix.map_apply, pow_zero, Matrix.vecMulVec_apply, star_trivial, one_mul]
    | succ n ih =>
      rw [show A.map (· ^ (n + 1)) = A.map (· ^ n) ⊙ A from
        Matrix.ext fun i j => pow_succ (A i j) n]
      exact ih.hadamard hA
  have hs : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • A.map (· ^ n)) (A.map Real.exp) := by
    rw [Real.exp_eq_exp_ℝ]
    exact Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j =>
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (A i j)
  exact Matrix.nonneg_iff_posSemidef.mp <| hs.nonneg fun n =>
    ((hp n).smul (inv_nonneg.mpr (Nat.cast_nonneg _))).nonneg

variable [Fintype ι]

/-- The inter-column kernel on a finite mesh, with the slot width absorbed into `K`. -/
theorem posSemidef_exp_dotProduct (x : α → ι → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    (Matrix.of fun a b => Real.exp (K * ∑ i, x a i * x b i)).PosSemidef := by
  have h := posSemidef_map_exp ((Matrix.posSemidef_self_mul_conjTranspose
    (Matrix.of x)).smul hK)
  convert h using 1
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]

/-- A diagonal weight on both sides preserves positivity. The weight can include
the square root of the bare column mass and the half-action of a signed internal seam. -/
theorem posSemidef_weighted_exp_dotProduct (x : α → ι → ℝ) (d : α → ℝ)
    {K : ℝ} (hK : 0 ≤ K) :
    (Matrix.of fun a b => d a * Real.exp (K * ∑ i, x a i * x b i) * d b).PosSemidef := by
  have h := (Matrix.posSemidef_vecMulVec_self_star d).hadamard (posSemidef_exp_dotProduct x hK)
  convert h using 1
  ext a b
  simp only [Matrix.hadamard_apply, Matrix.vecMulVec_apply, star_trivial,
    Matrix.of_apply, mul_right_comm (d a) (d b)]

end TFIMCKG
