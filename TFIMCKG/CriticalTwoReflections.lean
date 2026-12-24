module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.NoncommRing

/-! Algebra of the flag reflections used in the finite propagation argument
of the pinned manuscript, Proposition 5.4. -/

@[expose] public section

namespace TFIMCKG

open Polynomial Polynomial.Chebyshev

/-- The two-reflection compression identity in the ambient algebra. In the corner
with unit `P`, the Chebyshev argument is `2 * P * Q * P - P`. The two outside
factors of `P` make polynomial evaluation use that unit, even at degree zero. -/
theorem chebyshev_compression_of_two_reflections {A : Type*} [Ring A]
    (P Q : A) (hP : P * P = P) (hQ : Q * Q = Q) (n : ℕ) :
    P * ((2 * P - 1) * (2 * Q - 1)) ^ n * P =
      P * aeval (2 * P * Q * P - P) (T ℤ (n : ℤ)) * P := by
  let R := 2 * P - 1
  let S := 2 * Q - 1
  let W := R * S
  let V := S * R
  let x := 2 * P * Q * P - P
  change P * W ^ n * P = P * aeval x (T ℤ (n : ℤ)) * P
  have hR : R * R = 1 := by
    dsimp [R]
    noncomm_ring [hP]
  have hS : S * S = 1 := by
    dsimp [S]
    noncomm_ring [hQ]
  have hVW : V * W = 1 := by
    dsimp [V, W]
    calc
      S * R * (R * S) = S * (R * R) * S := by noncomm_ring
      _ = 1 := by rw [hR, mul_one, hS]
  have hPR : P * R = P := by
    dsimp [R]
    noncomm_ring [hP]
  have hPX : P * x = x := by
    dsimp [x]
    noncomm_ring
    simp only [← mul_assoc, hP]
  have hXP : x * P = x := by
    dsimp [x]
    noncomm_ring [hP]
  have hVisit : P * W * P = x := by
    dsimp [W]
    rw [← mul_assoc, hPR]
    dsimp [S, x]
    noncomm_ring [hP]
  have hStep : P * (W + V) = 2 * x := by
    dsimp [W, V]
    rw [mul_add, ← mul_assoc P R S, hPR]
    dsimp [R, S, x]
    noncomm_ring [hP]
  have hPow (k : ℕ) : W ^ (k + 2) = (W + V) * W ^ (k + 1) - W ^ k := by
    rw [add_mul, ← pow_succ', pow_succ' W k, ← mul_assoc V W, hVW, one_mul]
    abel
  induction n using Nat.twoStepInduction with
  | zero => simp [hP]
  | one => simpa [hPX, hXP] using hVisit
  | more n ih0 ih1 =>
    have hidx : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; rfl
    have hidx' : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hidx, T_add_two, hidx', map_sub, aeval_mul, aeval_mul, aeval_X, map_ofNat]
    have hLeft : P * W ^ (n + 2) * P =
        (2 * x) * (P * W ^ (n + 1) * P) - P * W ^ n * P := by
      rw [hPow, mul_sub, sub_mul, ← mul_assoc P (W + V), hStep]
      noncomm_ring
      simp only [← mul_assoc, hXP]
      abel
    rw [hLeft, ih0, ih1]
    noncomm_ring
    simp only [← mul_assoc, hPX, hXP]
    abel

/-- Form of the identity in Proposition 5.4: the second projection is the
conjugate of the flag-vacuum projection by the dilated sweep. When `Uinv`
is the adjoint of the unitary `U`, `P * Uinv * P * U * P` is exactly the
ambient extension of the squared compressed sweep. -/
theorem chebyshev_compression_of_flag_sweep {A : Type*} [Ring A]
    (P U Uinv : A) (hP : P * P = P)
    (hU : U * Uinv = 1) (hUinv : Uinv * U = 1) (n : ℕ) :
    P * ((2 * P - 1) * Uinv * (2 * P - 1) * U) ^ n * P =
      P * aeval (2 * (P * Uinv * P * U * P) - P) (T ℤ (n : ℤ)) * P := by
  let Q := Uinv * P * U
  have hQ : Q * Q = Q := by
    dsimp [Q]
    calc
      Uinv * P * U * (Uinv * P * U) = Uinv * P * (U * Uinv) * P * U := by
        noncomm_ring
      _ = Uinv * P * U := by rw [hU, mul_one, mul_assoc Uinv P P, hP]
  have hreflection : (2 * P - 1) * Uinv * (2 * P - 1) * U =
      (2 * P - 1) * (2 * Q - 1) := by
    calc
      _ = (2 * P - 1) * (2 * Q - Uinv * U) := by dsimp [Q]; noncomm_ring
      _ = _ := by rw [hUinv]
  rw [hreflection, chebyshev_compression_of_two_reflections P Q hP hQ]
  have harg : 2 * P * Q * P - P = 2 * (P * Uinv * P * U * P) - P := by
    dsimp [Q]
    noncomm_ring
  rw [harg]

end TFIMCKG
