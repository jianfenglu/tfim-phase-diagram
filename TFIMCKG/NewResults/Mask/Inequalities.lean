module

public import TFIMCKG.NewResults.Mask.Double
public import TFIMCKG.NewResults.Mask.Order
public import TFIMCKG.NewResults.Walls.Ghost

/-!
# Aligned field increments and nonnegative-field double covers

L5531–L5533 and L5557–L5558. The inequalities concern arbitrary
nonnegative external fields on finite multigraphs. They also allow
zero edges and coincide with the uncrossed identity at the trivial
sheet permutation.
-/

public section
namespace TFIMCKG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (s d : E → V) {J : E → ℝ} {a b : V → ℝ}

private theorem mask_plain (J : E → ℝ) (a : V → ℝ) :
    maskSum s d (2 • J) (2 • J) 0 (2 • a) =
      (Fintype.card (SpinConfig V) : ℝ) * Real.exp (2 * fieldLogZ s d J a) := by
  simpa [two_mul] using maskSum_eq_card_mul_exp s d J a 0

private theorem mask_other (J : E → ℝ) (b : V → ℝ) :
    maskSum s d (2 • J) (2 • J) (2 • b) 0 =
      (Fintype.card (SpinConfig V) : ℝ) * Real.exp (2 * fieldLogZ s d J b) := by
  simpa [two_mul,fieldLogZ_neg] using maskSum_eq_card_mul_exp s d J 0 b

private theorem mask_zero (J : E → ℝ) :
    maskSum s d (2 • J) (2 • J) 0 0 =
      (Fintype.card (SpinConfig V) : ℝ) * Real.exp (2 * fieldLogZ s d J 0) := by
  simpa using mask_plain s d J 0

/-- The two replicas test the sum and difference of the two fields. -/
theorem fieldLogZ_add_sub_le (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fieldLogZ s d J (a + b) + fieldLogZ s d J (a - b) + 2 * fieldLogZ s d J 0 ≤
      2 * fieldLogZ s d J a + 2 * fieldLogZ s d J b := by
  have H := maskSum_opposite_le s d (show 0 ≤ 2 • J from by rw [two_smul]; exact add_nonneg hJ hJ)
    (show 0 ≤ 2 • b from by rw [two_smul]; exact add_nonneg hb hb)
    (show 0 ≤ 2 • a from by rw [two_smul]; exact add_nonneg ha ha)
  rw [maskSum_eq_card_mul_exp,mask_zero,mask_other,mask_plain,
    mul_mul_mul_comm,mul_mul_mul_comm _ (Real.exp (2 * fieldLogZ s d J b)),
    mul_le_mul_iff_right₀ (by positivity),← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp,add_comm (2 * fieldLogZ s d J b)] at H
  exact H

/-- Logarithm of the unsigned cover ratio relative to the product of
two single copies. A uniform field on both sheets can only increase it. -/
theorem log_sheetPartition_sub_mono (p : E → Bool) (hJ : 0 ≤ J) (ha : 0 ≤ a) :
    Real.log (sheetPartition s d J p 0 0) - 2 * fieldLogZ s d J 0 ≤
    Real.log (sheetPartition s d J p a 0) - 2 * fieldLogZ s d J a := by
  have H := maskSum_signed_le s d
    (show 0 ≤ 2 • J from by rw [two_smul]; exact add_nonneg hJ hJ)
    (show 0 ≤ 2 • a from by rw [two_smul]; exact add_nonneg ha ha)
    (fun e => (abs_sheetSign p e).le)
  have H' (b : V → ℝ) :
      maskSum s d (sheetSign p * (2 • J)) (2 • J) 0 (2 • b) =
        (Fintype.card (SpinConfig V) : ℝ) * sheetPartition s d J p b 0 := by
    simpa using maskSum_eq_card_mul_sheetPartition s d J p b 0
  have H₀ := H' 0
  rw [smul_zero] at H₀
  rw [H₀,H',mask_plain,mask_zero,mul_mul_mul_comm,
    mul_mul_mul_comm _ (sheetPartition s d J p a 0),mul_le_mul_iff_right₀ (by positivity)] at H
  have h₁ := sheetPartition_pos s d J p 0 0
  have h₂ := sheetPartition_pos s d J p a 0
  have hh := Real.log_le_log (mul_pos h₁ (Real.exp_pos _)) H
  rw [Real.log_mul h₁.ne' (Real.exp_pos _).ne',Real.log_mul h₂.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp] at hh
  linarith only [hh]

end TFIMCKG
