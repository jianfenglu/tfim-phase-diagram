module

public import TFIMCKG.GaussianBohr

/-! The Bohr functional calculus for a diagonal Hamiltonian can be evaluated
in its physical basis even when Mathlib chooses a different eigenbasis inside a
degenerate eigenspace. -/

@[expose] public noncomputable section

namespace TFIMCKG

open scoped Matrix BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem bohrMultiplier_diagonal_entry {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (e : n → ℝ) (hdiag : Q = Matrix.diagonal (fun a => (e a : ℂ)))
    (f : ℝ → ℂ) (S : Matrix n n ℂ) (a b : n) :
    bohrMultiplier hQ f S a b = f (e a - e b) * S a b := by
  classical
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hQ.eigenvalues i : ℂ))
  let M : Matrix n n ℂ := Matrix.of (fun r s => f (e r - e s) * S r s)
  have hl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have hr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hs : Q = U * D * Uᴴ := hQ.spectral_theorem
  have hu : Q * U = U * D := by rw [hs, mul_assoc (U*D), hl, mul_one]
  have he (r i : n) (h : U r i ≠ 0) : e r = hQ.eigenvalues i := by
    have h' := congrFun (congrFun hu r) i
    rw [hdiag, Matrix.diagonal_mul, Matrix.mul_diagonal] at h'
    have h'' : ((e r : ℂ) - (hQ.eigenvalues i : ℂ)) * U r i = 0 := by
      rw [sub_mul, h', mul_comm (U r i), sub_self]
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp h'').resolve_right h)
  have hB : Uᴴ * M * U =
      Matrix.of (fun i j => f (hQ.eigenvalues i-hQ.eigenvalues j) * (Uᴴ*S*U) i j) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro r _
    by_cases hx : U r i = 0
    · simp [Matrix.conjTranspose_apply, hx]
    by_cases hy : U s j = 0
    · simp [hy]
    simp only [M, Matrix.of_apply, he _ _ hx, he _ _ hy]
    ring
  have hout : bohrMultiplier hQ f S = M := by
    change U * (Matrix.of _) * Uᴴ = M
    rw [← hB]
    calc
      _ = (U*Uᴴ)*M*(U*Uᴴ) := by simp only [mul_assoc]
      _ = _ := by rw [hr, one_mul, mul_one]
  exact congrFun (congrFun hout a) b

/-- Entrywise Fourier transform, in longitudinal spin coordinates. -/
theorem gaussianJump_diagonal_entry {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (e : n → ℝ) (hdiag : Q = Matrix.diagonal (fun a => (e a : ℂ)))
    (S : Matrix n n ℂ) (z : ℝ) (a b : n) :
    gaussianJump Q S z a b =
      ((gaussianNormalization : ℂ) * (Real.sqrt Real.pi : ℂ) *
      (Real.exp (-((e a-e b-z)^2)/4) : ℂ)) * S a b := by
  rw [gaussianJump_eq_bohrMultiplier hQ, bohrMultiplier_diagonal_entry hQ e hdiag]

end TFIMCKG

