module

public import TFIMCKG.NewResults.Mask.Inequalities
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# The ordinary cover dominates the same twist on one copy

K.3.1, L5584–5589. After the agreement decomposition, placing
the twist on each complementary mask is bounded by placing the
two twists on independent masks. All four sums have the same
normalization.
-/

public section
namespace TFIMCKG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (s d : E → V) {J : E → ℝ}

/-- Relabel the mask by its complement, keeping the original sum over
all spins in each factor. -/
theorem maskSum_swap (J P : E → ℝ) (a b : V → ℝ) :
    maskSum s d J P a b = maskSum s d P J b a := by
  have hi : Function.Involutive (fun c : SpinConfig V => cᶜ) := fun c => compl_compl c
  refine Fintype.sum_equiv (hi.toPerm _) _ _ fun c => ?_
  change Real.exp (maskLogZ s d J a c + maskLogZ s d P b cᶜ) =
    Real.exp (maskLogZ s d P b cᶜ + maskLogZ s d J a cᶜᶜ)
  rw [compl_compl,add_comm]

theorem maskSum_twist_le {σ : E → ℝ} (hJ : 0 ≤ J) (hσ : ∀ e, |σ e| ≤ 1) :
    maskSum s d (σ * J) (σ * J) 0 0 * maskSum s d J J 0 0 ≤
      maskSum s d (σ * J) J 0 0 ^ 2 := by
  rw [sq]
  conv_rhs => rhs; rw [maskSum_swap]
  unfold maskSum
  refine four_functions_theorem_univ _ _ _ _ (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le) (fun c t => ?_)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have h := maskLogZ_signed_le s d hJ hσ cᶜ tᶜ
  rw [← compl_sup, ← compl_inf, add_comm (maskLogZ s d (σ * J) 0 (c ⊔ t)ᶜ)] at h
  rw [add_add_add_comm,add_add_add_comm (maskLogZ s d (σ * J) 0 (c ⊓ t))]
  exact add_le_add (maskLogZ_signed_le s d hJ hσ c t) h

theorem log_twist_le_log_sheetPartition (hJ : 0 ≤ J) (p : E → Bool) :
    fieldLogZ s d (sheetSign p * J) 0 + fieldLogZ s d J 0 ≤
      Real.log (sheetPartition s d J p 0 0) := by
  have H := maskSum_twist_le s d (show 0 ≤ 2 • J from by rw [two_smul]; exact add_nonneg hJ hJ)
    (fun e => (abs_sheetSign p e).le)
  have hz (P : E → ℝ) :
      maskSum s d (2 • P) (2 • P) 0 0 =
        (Fintype.card (SpinConfig V) : ℝ) * Real.exp (2 * fieldLogZ s d P 0) := by
    simpa [two_mul] using maskSum_eq_card_mul_exp s d P 0 0
  have he := maskSum_eq_card_mul_sheetPartition s d J p 0 0
  simp only [smul_zero] at he
  have ht := hz (sheetSign p * J)
  simp only [← mul_smul_comm] at ht
  rw [ht,hz,he,mul_pow,mul_mul_mul_comm,← sq,mul_le_mul_iff_right₀ (by positivity)] at H
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _)) H
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp,Real.log_pow] at hl
  norm_num at hl
  linarith only [hl]

/-- A nonnegative field on both sheets increases the cover ratio. -/
theorem twist_le_sheetPartition (hJ : 0 ≤ J) (p : E → Bool) {a : V → ℝ} (ha : 0 ≤ a) :
    fieldLogZ s d (sheetSign p * J) 0 - fieldLogZ s d J 0 ≤
      Real.log (sheetPartition s d J p a 0) - 2 * fieldLogZ s d J a := by
  refine le_trans ?_ (log_sheetPartition_sub_mono s d p hJ ha)
  linarith only [log_twist_le_log_sheetPartition s d hJ p]

end TFIMCKG
