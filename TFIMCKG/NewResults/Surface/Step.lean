module

public import TFIMCKG.NewResults.Surface.Column

/-!
# Growth in the free height

Appendix J.4.1, p. 127, L5088–5094. After dividing by the appropriate
power of the Perron root, every spectral term in the free-end quadratic
form is nonnegative and nonincreasing in the number of transfer steps.
-/

public noncomputable section
namespace TFIMCKG

open Matrix

/-- Growth of a diagonal quadratic form between two transfer powers. -/
theorem TransferSpectrum.bilinear_step {X : Type} [Fintype X] [DecidableEq X]
    {T : Matrix X X ℝ} (S : TransferSpectrum T) (v : X → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    v ⬝ᵥ (T ^ n) *ᵥ v ≤ (v ⬝ᵥ (T ^ m) *ᵥ v) * S.root ^ (n-m) := by
  rw [S.bilinear, S.bilinear, mul_right_comm (S.root ^ m), ← pow_add, Nat.add_sub_of_le hmn]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum ?_))
    (pow_nonneg S.root_pos.le _)
  intro i _
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (S.ratio_mem i).1 (S.ratio_mem i).2.le hmn) (mul_self_nonneg _)

/-- Each additional free row costs at most the logarithm of the Perron
root for the fixed periodic circumference. -/
theorem cylinderLogZ_free_step {K g : ℝ} {M W h k : ℕ}
    (S : TransferSpectrum (cylinderTransfer K g K W M)) (hh : 1 ≤ h) (hk : h ≤ k) :
    cylinderLogZ K g K 0 M W k ≤
      cylinderLogZ K g K 0 M W h + ((k : ℝ) - h) * Real.log S.root := by
  rw [← Real.exp_le_exp, Real.exp_add, ← Nat.cast_sub hk, Real.exp_nat_mul,
    Real.exp_log S.root_pos]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hh.trans hk))
  rw [Nat.succ_sub_succ_eq_sub, exp_cylinderLogZ_eq_openEnd, exp_cylinderLogZ_eq_openEnd]
  exact S.bilinear_step _ (Nat.le_of_succ_le_succ hk)

end TFIMCKG
