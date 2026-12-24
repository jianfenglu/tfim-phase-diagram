module

public import TFIMCKG.NewResults.Plateau.Split

/-!
# Integer approximation from a small trace drop

Appendix I.5.4 and I.7.1, L4725 and L4784. The integer counts the
eigenvalue ratios whose chosen power reaches one half. The error is
bounded by twice the decrease in the trace on doubling the length.
-/

public section
namespace TFIMCKG

private theorem half_round_error {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    |t - (if 1 / 2 ≤ t then 1 else 0)| ≤ 2 * (t - t * t) := by
  split
  · rename_i h
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]
  · rename_i h
    rw [sub_zero, abs_of_nonneg ht]
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge h))]

/-- Count the powered ratios at least one half. This bounds the error
also for the zeroth moment, where the count equals the dimension. -/
theorem exists_nat_near_sum_pow {X : Type*} [Fintype X] (u : X → ℝ)
    (hu : ∀ i, u i ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    ∃ k : ℕ, |(∑ i, u i ^ n) - k| ≤ 2 * ((∑ i, u i ^ n) - ∑ i, u i ^ (n+n)) := by
  refine ⟨(Finset.univ.filter fun i => 1 / 2 ≤ u i ^ n).card, ?_⟩
  rw [← Finset.sum_boole, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [pow_add]
  exact half_round_error (pow_nonneg (hu i).1 _) (pow_le_one₀ (hu i).1 (hu i).2.le)

/-- The same total trace drop controls the distance of the odd mass
to a nonnegative integer. -/
theorem TransferSpectrum.exists_nat_near_oddMass {X : Type} [Fintype X] [DecidableEq X]
    {T : Matrix X X ℝ} (S : TransferSpectrum T) {P : Equiv.Perm X}
    (hP : Function.Involutive P)
    (hT : ∀ (n : ℕ) (x y : X), (T ^ n) (P x) (P y) = (T ^ n) x y)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, |S.oddMass P n - k| ≤
      2 * ((∑ i, S.ratio i ^ n) - ∑ i, S.ratio i ^ (n+n)) := by
  obtain ⟨u, hu, hm⟩ := S.exists_odd_spectrum hP hT
  obtain ⟨k, hk⟩ := exists_nat_near_sum_pow u hu n
  rw [← hm n hn, ← hm (n+n) (by omega)] at hk
  exact ⟨k, hk.trans (mul_le_mul_of_nonneg_left (S.oddMass_drop_le hP hT hn) zero_le_two)⟩

end TFIMCKG
