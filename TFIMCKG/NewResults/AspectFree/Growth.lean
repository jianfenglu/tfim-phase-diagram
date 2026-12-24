module

public import TFIMCKG.NewResults.AspectFree.Interpolation

/-!
# Persistence of the normalized odd trace

Appendix J.3.6, p. 126, L5055–5063. Midpoint log-convexity propagates
a lower bound for the ratio of successive traces along any arithmetic
progression. This gives a uniform lower bound at every fixed aspect
without passing eigenvalues to a limit.
-/

public section

namespace TFIMCKG.TransferSpectrum

variable {δ C : ℝ}

section

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}
  (S : TransferSpectrum T) {P : Equiv.Perm X} (hP : Function.Involutive P)
  (hT : ∀ (n : ℕ) (x y : X), (T ^ n) (P x) (P y) = (T ^ n) x y)

include hP hT

/-- After the first step from `n` to `n + j`, each further step of size `j`
retains at least the fraction `δ / C` of the preceding odd trace. -/
theorem oddMass_geometric_lower (hδ : 0 < δ) (hC : 0 < C) {n j : ℕ}
    (hm : δ ≤ S.oddMass P (n + j)) (hn : S.oddMass P n ≤ C) (A : ℕ) :
    δ * (δ / C) ^ A ≤ S.oddMass P (n + j + A * j) := by
  let q := δ / C
  have hq : 0 < q := div_pos hδ hC
  have hs (k : ℕ) : δ * q ^ k ≤ S.oddMass P (n + k * j + j) ∧
      q * S.oddMass P (n + k * j) ≤ S.oddMass P (n + k * j + j) := by
    induction k with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero, pow_zero, mul_one]
      exact ⟨hm, (mul_le_mul_of_nonneg_left hn hq.le).trans
        ((div_mul_cancel₀ δ hC.ne').le.trans hm)⟩
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      have hp : 0 < S.oddMass P (n + k * j) :=
        ((mul_pos hδ (pow_pos hq k)).trans_le ih.1).trans_le
          (S.oddMass_antitone hP hT (Nat.le_add_right _ _))
      have hstep : q * S.oddMass P (n + k * j + j) ≤ S.oddMass P (n + k * j + j + j) := by
        apply (mul_le_mul_iff_right₀ hp).mp
        rw [← mul_assoc, mul_comm _ q]
        refine (mul_le_mul_of_nonneg_right ih.2 (S.oddMass_nonneg hP hT _)).trans ?_
        rw [← sq]
        exact S.oddMass_sq_le_mul hP hT (by omega)
      refine ⟨?_, hstep⟩
      rw [pow_succ', mul_left_comm]
      exact (mul_le_mul_of_nonneg_left ih.1 hq.le).trans hstep
  rw [add_right_comm]
  exact (hs A).1

/-- Lower bound at a prescribed height, uniform in the underlying transfer matrix. -/
theorem oddMass_lower (hδ : 0 < δ) (hC : 0 < C) {A n m H : ℕ}
    (hnm : 2 * n ≤ m) (hH : H ≤ A * n)
    (hm : δ ≤ S.oddMass P m) (hn : S.oddMass P n ≤ C) :
    δ * (δ / C) ^ A ≤ S.oddMass P H := by
  have h₂ : δ ≤ S.oddMass P (n + n) := hm.trans (S.oddMass_antitone hP hT (by omega))
  exact (S.oddMass_geometric_lower hP hT hδ hC h₂ hn A).trans
    (S.oddMass_antitone hP hT (by omega))

end

/-- The constant is chosen before the finite state space, matrix and heights. -/
theorem exists_oddMass_lower (hδ : 0 < δ) (hC : 0 < C) (A : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}
      (S : TransferSpectrum T) {P : Equiv.Perm X}, Function.Involutive P →
      (∀ (n : ℕ) (x y : X), (T ^ n) (P x) (P y) = (T ^ n) x y) →
      ∀ n m H : ℕ, 2 * n ≤ m → H ≤ A * n →
        δ ≤ S.oddMass P m → S.oddMass P n ≤ C → b ≤ S.oddMass P H := by
  refine ⟨δ * (δ / C) ^ A, mul_pos hδ (pow_pos (div_pos hδ hC) A), ?_⟩
  intro X _ _ T S P hP hT n m H hnm hH hm hn
  exact S.oddMass_lower hP hT hδ hC hnm hH hm hn

end TFIMCKG.TransferSpectrum
