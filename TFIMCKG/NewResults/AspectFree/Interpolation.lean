module

public import TFIMCKG.NewResults.AspectFree.Odd
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Log-convexity of the normalized odd trace

Appendix J.3.6, p. 126, L5055–5063. Cauchy–Schwarz at the midpoint of
two heights gives a bound that also applies when the odd sector vanishes.
-/

public section

namespace TFIMCKG.TransferSpectrum

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}
  (S : TransferSpectrum T) {P : Equiv.Perm X} (hP : Function.Involutive P)
  (hT : ∀ (n : ℕ) (x y : X), (T ^ n) (P x) (P y) = (T ^ n) x y)

include hP hT

/-- Midpoint interpolation for any three equally spaced heights. -/
theorem oddMass_sq_le_mul {n k m : ℕ} (hk : 2 * k = n + m) :
    S.oddMass P k ^ 2 ≤ S.oddMass P n * S.oddMass P m := by
  simp only [S.oddMass_eq_sum_oddWeight hP hT]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => mul_nonneg (S.oddWeight_nonneg P i) (pow_nonneg (S.ratio_mem i).1 _))
    (fun i _ => mul_nonneg (S.oddWeight_nonneg P i) (pow_nonneg (S.ratio_mem i).1 _)) ?_
  intro i _
  rw [mul_pow, ← pow_mul, Nat.mul_comm k 2, hk, pow_add, sq, mul_mul_mul_comm]

/-- The three heights start at `n` and increase by `j` at each step. -/
theorem oddMass_logConvex (n j : ℕ) :
    S.oddMass P (n + j) ^ 2 ≤ S.oddMass P n * S.oddMass P (n + 2 * j) :=
  S.oddMass_sq_le_mul hP hT (by omega)

end TFIMCKG.TransferSpectrum
