module

public import TFIMCKG.NewResults.Plateau.Project

/-!
# The even remainder of the transfer trace

Appendix I.5.4 and I.7.1, L4725 and L4784. After subtracting the
Perron term, the complementary even trace is a sum of squared even
components with nonnegative weights. Its decrease compares the odd
trace drop with the total trace drop.
-/

public noncomputable section
namespace TFIMCKG.TransferSpectrum

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}
    (S : TransferSpectrum T) {P : Equiv.Perm X}
    (hP : Function.Involutive P)
    (hT : ∀ (n : ℕ) (x y : X), (T ^ n) (P x) (P y) = (T ^ n) x y)

include hP hT

private theorem even_diagonal (x : X) (n : ℕ) :
    ((T ^ n) x x + (T ^ n) x (P x)) / (2 * S.root ^ n) =
      S.vec x ^ 2 + ∑ i, ((S.mode i x + S.mode i (P x)) / 2) ^ 2 * S.ratio i ^ n := by
  have hv : S.vec (P x) = S.vec x := S.vec_eq_of_diag (fun k => hT k x x)
  have hd := hT n x x
  have ho : (T ^ n) (P x) x = (T ^ n) x (P x) := by
    simpa only [hP x] using hT n x (P x)
  have hs (a b c : ℝ) :
      ((a + b) / 2) ^ 2 * c = (a * a * c + a * b * c + (b * a * c + b * b * c)) / 4 := by ring
  rw [div_eq_iff (mul_pos zero_lt_two (pow_pos S.root_pos _)).ne']
  simp only [S.power, hv, hs, ← Finset.sum_div, Finset.sum_add_distrib] at hd ho ⊢
  linarith only [hd, ho]

private theorem even_remainder {n : ℕ} (hn : 1 ≤ n) :
    (∑ i, S.ratio i ^ n) - S.oddMass P n =
      ∑ x, ∑ i, ((S.mode i x + S.mode i (P x)) / 2) ^ 2 * S.ratio i ^ n := by
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => S.even_diagonal hP hT x n
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, S.unit] at hs
  change ((T ^ n).trace + _) / _ = _ at hs
  rw [oddMass, eq_sub_of_add_eq' hs.symm, S.trace n hn]
  have hr := S.root_pos
  field_simp
  ring

/-- The odd sector is part of the nonleading spectrum. -/
theorem oddMass_le_sum_pow_ratio {n : ℕ} (hn : 1 ≤ n) :
    S.oddMass P n ≤ ∑ i, S.ratio i ^ n := by
  rw [← sub_nonneg, S.even_remainder hP hT hn]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (pow_nonneg (S.ratio_mem i).1 _)

/-- Doubling decreases the odd mass by at most the drop in the total nonleading mass. -/
theorem oddMass_drop_le {n : ℕ} (hn : 1 ≤ n) :
    S.oddMass P n - S.oddMass P (n+n) ≤
      (∑ i, S.ratio i ^ n) - ∑ i, S.ratio i ^ (n+n) := by
  rw [sub_le_sub_iff, add_comm (S.oddMass P n), ← sub_le_sub_iff,
    S.even_remainder hP hT hn, S.even_remainder hP hT (by omega : 1 ≤ n+n)]
  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (S.ratio_mem i).1 (S.ratio_mem i).2.le (Nat.le_add_right n n))
    (sq_nonneg _)

end TFIMCKG.TransferSpectrum
