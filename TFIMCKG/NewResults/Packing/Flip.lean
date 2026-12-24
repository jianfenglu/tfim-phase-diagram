module

public import TFIMCKG.NewResults.Packing.Reversal

/-!
# Decay of the normalized odd trace

Appendix J.1.2, p. 118, L4850–4854. The odd part of each power has
a Gram expansion obtained by subtracting reversed modes. Together with
composition of the odd kernels, this bounds the trace at a sum of lengths
by the product of the two traces. No parity-adapted eigenbasis is needed.
-/

@[expose] public noncomputable section

namespace TFIMCKG.TransferSpectrum

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}
  (S : TransferSpectrum T) {P : Equiv.Perm X}

private def oddEntry (P : Equiv.Perm X) (n : ℕ) (x y : X) : ℝ :=
  ((T ^ n) x y - (T ^ n) x (P y)) / (2 * S.root ^ n)

private def oddMode (P : Equiv.Perm X) (i x : X) : ℝ :=
  (S.mode i x - S.mode i (P x)) / 2

private theorem oddMass_eq_sum (P : Equiv.Perm X) (n : ℕ) :
    S.oddMass P n = ∑ x, S.oddEntry P n x x := by
  rw [oddMass, Matrix.trace, ← Finset.sum_sub_distrib, Finset.sum_div]
  rfl

variable (hP : Function.Involutive P)
  (hT : ∀ (n : ℕ) (x y : X), (T ^ n) (P x) (P y) = (T ^ n) x y)

include hP hT

private theorem oddEntry_eq_sum (n : ℕ) (x y : X) :
    S.oddEntry P n x y = ∑ i, S.oddMode P i x * S.oddMode P i y * S.ratio i ^ n := by
  have hv (x : X) : S.vec (P x) = S.vec x := S.vec_eq_of_diag (fun k => hT k x x)
  have hy : (T ^ n) (P x) y = (T ^ n) x (P y) := by
    simpa only [hP y] using hT n x (P y)
  have hr := S.root_pos
  have he : 4 * S.root ^ n * S.oddEntry P n x y =
      ((T ^ n) x y - (T ^ n) x (P y)) -
        ((T ^ n) (P x) y - (T ^ n) (P x) (P y)) := by
    rw [oddEntry, hy, hT]
    field_simp
    ring
  apply mul_left_cancel₀ (show (4 : ℝ) * S.root ^ n ≠ 0 by positivity)
  rw [he]
  simp only [S.power, hv, ← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold oddMode
  ring

theorem oddMass_nonneg (n : ℕ) : 0 ≤ S.oddMass P n := by
  simp only [S.oddMass_eq_sum, S.oddEntry_eq_sum hP hT]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_self_nonneg _) (pow_nonneg (S.ratio_mem i).1 _)

theorem oddMass_antitone : Antitone (S.oddMass P) := by
  intro n m h
  simp only [S.oddMass_eq_sum, S.oddEntry_eq_sum hP hT]
  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (S.ratio_mem i).1 (S.ratio_mem i).2.le h) (mul_self_nonneg _)

/-- Reindexing the intermediate column by the reversal collapses the
two odd projections to a single one. -/
private theorem oddEntry_add (n m : ℕ) (x z : X) :
    S.oddEntry P (n + m) x z =
      ∑ y, S.oddEntry P n x y * S.oddEntry P m y z := by
  have hp (w : X) : (∑ y, (T ^ n) x (P y) * (T ^ m) y w) =
      ∑ y, (T ^ n) x y * (T ^ m) y (P w) :=
    Fintype.sum_equiv P _ _ fun y => by rw [hT]
  simp only [oddEntry, pow_add, Matrix.mul_apply, div_mul_div_comm,
    sub_mul, mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib, hp, hP z]
  have hr := S.root_pos
  field_simp
  ring

/-- The pointwise estimate follows by squaring the two-by-two determinant
of a pair of odd modes at `x` and `y`. -/
private theorem oddEntry_mul_le (n m : ℕ) (x y : X) :
    2 * (S.oddEntry P n x y * S.oddEntry P m y x) ≤
      S.oddEntry P n x x * S.oddEntry P m y y + S.oddEntry P n y y * S.oddEntry P m x x := by
  simp only [S.oddEntry_eq_sum hP hT, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hw := mul_nonneg (pow_nonneg (S.ratio_mem i).1 n) (pow_nonneg (S.ratio_mem j).1 m)
  have hs := sq_nonneg (S.oddMode P i x * S.oddMode P j y - S.oddMode P i y * S.oddMode P j x)
  linear_combination mul_nonneg hs hw

theorem oddMass_add_le (n m : ℕ) :
    S.oddMass P (n + m) ≤ S.oddMass P n * S.oddMass P m := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) fun y _ => S.oddEntry_mul_le hP hT n m x y
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  rw [← two_mul] at h
  simp only [S.oddMass_eq_sum, S.oddEntry_add hP hT]
  exact (mul_le_mul_iff_right₀ zero_lt_two).mp h

/-- A bound at one positive length improves exponentially at its multiples. -/
theorem oddMass_power_le {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : n * k ≤ m) :
    S.oddMass P m ≤ S.oddMass P n ^ k := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Nat.mul_succ] at hm
    by_cases hj : j = 0
    · subst j
      rw [pow_one]
      exact S.oddMass_antitone hP hT (by omega)
    have hmn : n ≤ m := by omega
    have h := ih (m - n) (by omega) (k := j) (by omega) (by omega)
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (S.oddMass_nonneg hP hT n))
    simpa only [Nat.sub_add_cancel hmn] using S.oddMass_add_le hP hT (m - n) n

end TFIMCKG.TransferSpectrum
