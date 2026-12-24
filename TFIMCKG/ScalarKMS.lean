module

public import TFIMCKG.GaussianBohr
public import TFIMCKG.GibbsSquareRoot
public import Mathlib.Tactic.FieldSimp

/-! Scalar detailed-balance identity for the coherent correction and loss term. -/

@[expose] public section

namespace TFIMCKG

/-- The two coefficients in the coherent and loss terms are exchanged by
the Gibbs half-weight. This identity is applied to each Bohr difference. -/
theorem exp_neg_two_mul_one_add_tanh (t : ℝ) :
    Real.exp (-2 * t) * (1 + Real.tanh t) = 1 - Real.tanh t := by
  rw [Real.tanh_eq]
  have hp : 0 < Real.exp t + Real.exp (-t) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have he : Real.exp (-2 * t) * Real.exp t = Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  field_simp [ne_of_gt hp]
  simp only [← neg_mul]
  linear_combination 2 * he

theorem exp_neg_half_mul_one_add_tanh_quarter (ω : ℝ) :
    Real.exp (-ω / 2) * (1 + Real.tanh (ω / 4)) = 1 - Real.tanh (ω / 4) := by
  have h : -ω/2 = -2 * (ω/4) := by ring
  rw [h]
  exact exp_neg_two_mul_one_add_tanh _

theorem exp_tanh_balance (a b : ℝ) :
    Real.exp (-a/2) * (1 + Real.tanh ((a-b)/4)) =
      (1 - Real.tanh ((a-b)/4)) * Real.exp (-b/2) := by
  have he : Real.exp (-a/2) = Real.exp (-b/2) * Real.exp (-(a-b)/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, mul_assoc, exp_neg_half_mul_one_add_tanh_quarter]
  exact mul_comm _ _

open scoped Matrix

/-- The Gibbs half-weight intertwines the two loss-plus-coherent factors.
The trace normalizer cancels, so this is stated for the unnormalized weight. -/
theorem gaussian_loss_balance {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (T : Matrix n n ℂ) :
    let S := gibbsWeight ((1/2 : ℝ) • Q)
    let B := bohrMultiplier hQ (fun ω => (Real.tanh (ω/4) : ℂ)) T
    S * (T + B) = (T - B) * S := by
  let U : Matrix n n ℂ := hQ.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal
    (fun i => (Real.exp (-hQ.eigenvalues i / 2) : ℂ))
  let C := Uᴴ * T * U
  let M := Matrix.of fun i j => (Real.tanh ((hQ.eigenvalues i - hQ.eigenvalues j)/4) : ℂ) * C i j
  have hleft : Uᴴ * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have hright : U * Uᴴ = 1 := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hS : gibbsWeight ((1/2 : ℝ) • Q) = U * D * Uᴴ := by
    unfold gibbsWeight
    have hscale : -((1/2 : ℝ) • Q) = (((-1/2 : ℝ) : ℂ) • Q) := by
      rw [← neg_smul]
      change (((-(1/2) : ℝ) : ℂ) • Q) = _
      norm_num
    rw [hscale, exp_smul_spectral hQ]
    have hd (i : n) : Complex.exp (((-1/2 : ℝ) : ℂ)* (hQ.eigenvalues i : ℂ)) =
        (Real.exp (-hQ.eigenvalues i/2) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    simp only [D, hd, U]
  have hT : U * C * Uᴴ = T := by
    calc
      _ = (U * Uᴴ) * T * (U * Uᴴ) := by dsimp [C]; simp only [mul_assoc]
      _ = T := by rw [hright, one_mul, mul_one]
  have hB : bohrMultiplier hQ (fun ω => (Real.tanh (ω/4) : ℂ)) T = U * M * Uᴴ := rfl
  have hD : D * (C + M) = (C - M) * D := by
    apply Matrix.ext
    intro i j
    simp only [D, M, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
      Matrix.sub_apply, Matrix.of_apply]
    have he := congrArg Complex.ofReal (exp_tanh_balance (hQ.eigenvalues i) (hQ.eigenvalues j))
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one] at he
    calc
      _ = ((Real.exp (-hQ.eigenvalues i/2) : ℂ) *
          (1 + (Real.tanh ((hQ.eigenvalues i-hQ.eigenvalues j)/4) : ℂ))) * C i j := by ring
      _ = _ := by rw [he]; ring
  dsimp only
  rw [hS, hB, ← hT]
  rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hu (X Y : Matrix n n ℂ) : (U*X*Uᴴ)*(U*Y*Uᴴ) = U*(X*Y)*Uᴴ := by
    calc
      _ = U*X*(Uᴴ*U)*Y*Uᴴ := by simp only [mul_assoc]
      _ = _ := by simp only [hleft, mul_one, mul_assoc]
  rw [hu, hu, hD]

/-- Normalization of the Gibbs half-weight preserves loss intertwining. -/
theorem gaussian_loss_balance_gibbsSqrt {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (T : Matrix n n ℂ) :
    let B := bohrMultiplier hQ (fun ω => (Real.tanh (ω/4) : ℂ)) T
    gibbsSqrt Q hQ * (T + B) = (T - B) * gibbsSqrt Q hQ := by
  dsimp only [gibbsSqrt]
  rw [Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg (fun M : Matrix n n ℂ =>
    (Real.sqrt (partitionFunction Q))⁻¹ • M) (gaussian_loss_balance hQ T)

/-- The coherent and anticommutator factors intertwine under the normalized
Gibbs sandwich, before including their common scalar `-1/2`. -/
theorem gaussian_loss_sandwich {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (T A : Matrix n n ℂ) :
    let B := bohrMultiplier hQ (fun ω => (Real.tanh (ω/4) : ℂ)) T
    let S := gibbsSqrt Q hQ
    S * ((T+B)*A + A*(T-B)) * S =
      (T-B)*(S*A*S) + (S*A*S)*(T+B) := by
  let B := bohrMultiplier hQ (fun ω => (Real.tanh (ω/4) : ℂ)) T
  let S := gibbsSqrt Q hQ
  have h : S * (T + B) = (T - B) * S := gaussian_loss_balance_gibbsSqrt hQ T
  change S * ((T+B)*A + A*(T-B)) * S =
      (T-B)*(S*A*S) + (S*A*S)*(T+B)
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  · calc
      _ = (S*(T+B))*(A*S) := by simp only [mul_assoc]
      _ = _ := by rw [h]; simp only [mul_assoc]
  · calc
      _ = (S*A)*((T-B)*S) := by simp only [mul_assoc]
      _ = _ := by rw [← h]; simp only [mul_assoc]

end TFIMCKG
