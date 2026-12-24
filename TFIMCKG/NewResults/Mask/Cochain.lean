module

public import TFIMCKG.NewResults.Mask.Double
import TFIMCKG.NewResults.Mask.Compatible
import TFIMCKG.NewResults.Mask.Order
import TFIMCKG.NewResults.Mask.Signed
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Association of two-sheet covers

Appendix I.3.1, p. 110, L4591–4602. The two cochains move to the
intersection of the disagreement masks. There the FK consistency tests
combine by addition modulo two. The agreement masks contribute the
ordinary zero-field lattice inequality.
-/

public section
namespace TFIMCKG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (s d : E → V) {J : E → ℝ}

/-- The signed ratios increase when restricted to the smaller mask.
Combine both signs there and leave the union unsigned. -/
theorem maskLogZ_twist_add_le (hJ : 0 ≤ J) (p q : E → Bool) (c t : SpinConfig V) :
    maskLogZ s d (sheetSign p * J) 0 c + maskLogZ s d (sheetSign q * J) 0 t ≤
      maskLogZ s d (sheetSign (fun e => p e ^^ q e) * J) 0 (c ⊓ t) +
        maskLogZ s d J 0 (c ⊔ t) := by
  have hp := maskLogZ_signed_le s d hJ (fun e => (abs_sheetSign p e).le) c t
  have hi := maskBonds_nonneg s d hJ (c ⊓ t)
  have hq := fieldLogZ_signed_ratio_antitone s d hi (maskBonds_mono s d hJ inf_le_right)
    (fun e => (abs_sheetSign q e).le)
  have h := fieldLogZ_twist_add_le s d hi p q
  simp only [maskLogZ, maskField_zero, maskBonds_mul] at hp ⊢
  linarith only [hp, hq, h]

/-- Sum over all masks, with the lattice order reversed for the complementary
color. The extra factor on the right is the ordinary two-replica weight. -/
theorem maskSum_twist_add_le (hJ : 0 ≤ J) (p q : E → Bool) :
    maskSum s d (sheetSign p * J) J 0 0 * maskSum s d (sheetSign q * J) J 0 0 ≤
      maskSum s d (sheetSign (fun e => p e ^^ q e) * J) J 0 0 * maskSum s d J J 0 0 := by
  unfold maskSum
  refine four_functions_theorem_univ _ _ _ _ (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le) (fun c t => ?_)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h := maskLogZ_field_le s d hJ le_rfl cᶜ tᶜ
  rw [← compl_sup, ← compl_inf, add_comm (maskLogZ s d J 0 (c ⊔ t)ᶜ)] at h
  rw [add_add_add_comm, add_add_add_comm
    (maskLogZ s d (sheetSign (fun e => p e ^^ q e) * J) 0 (c ⊓ t))]
  exact add_le_add (maskLogZ_twist_add_le s d hJ p q c t) h

/-- Unnormalized form of (I.5). Each cover contributes the same number
of free auxiliary spins in the mask decomposition. -/
theorem sheetPartition_twist_add_le (hJ : 0 ≤ J) (p q : E → Bool) :
    sheetPartition s d J p 0 0 * sheetPartition s d J q 0 0 ≤
      sheetPartition s d J (fun e => p e ^^ q e) 0 0 * Real.exp (2 * fieldLogZ s d J 0) := by
  have h := maskSum_twist_add_le s d
    (show 0 ≤ 2 • J from by rw [two_smul]; exact add_nonneg hJ hJ) p q
  have hs (r : E → Bool) :
      maskSum s d (sheetSign r * (2 • J)) (2 • J) 0 0 =
        (Fintype.card (SpinConfig V) : ℝ) * sheetPartition s d J r 0 0 := by
    simpa only [smul_zero] using maskSum_eq_card_mul_sheetPartition s d J r 0 0
  have hz := maskSum_eq_card_mul_exp s d J 0 0
  simp only [smul_zero, add_zero, sub_zero] at hz
  rw [← two_mul] at hz
  rw [hs, hs, hs, hz, mul_mul_mul_comm,
    mul_mul_mul_comm _ (sheetPartition s d J (fun e => p e ^^ q e) 0 0),
    mul_le_mul_iff_right₀ (by positivity)] at h
  exact h

/-- The ordinary partition enters squared, once per sheet. -/
theorem sheetPartition_twist_add_le_mul_sq (hJ : 0 ≤ J) (p q : E → Bool) :
    sheetPartition s d J p 0 0 * sheetPartition s d J q 0 0 ≤
      sheetPartition s d J (fun e => p e ^^ q e) 0 0 * (∑ x, fkSpinWeight s d J x) ^ 2 := by
  have h := sheetPartition_twist_add_le s d hJ p q
  rw [two_mul, Real.exp_add, ← sq, fieldLogZ,
    Real.exp_log (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _))] at h
  simpa only [disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Real.exp_zero, mul_one] using h

/-- Equation (I.5) for arbitrary binary edge cochains on a finite
ferromagnetic zero-field graph. -/
theorem sheetPartition_ratio_twist_add_le (hJ : 0 ≤ J) (p q : E → Bool) :
    sheetPartition s d J p 0 0 / (∑ x, fkSpinWeight s d J x) ^ 2 *
      (sheetPartition s d J q 0 0 / (∑ x, fkSpinWeight s d J x) ^ 2) ≤
    sheetPartition s d J (fun e => p e ^^ q e) 0 0 / (∑ x, fkSpinWeight s d J x) ^ 2 := by
  have hZ : 0 < (∑ x, fkSpinWeight s d J x) ^ 2 :=
    sq_pos_of_pos (disorderedSpinNormalized_den_pos _ fun _ =>
      Finset.prod_pos fun _ _ => Real.exp_pos _)
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hZ hZ), ← mul_assoc, div_mul_cancel₀ _ hZ.ne']
  exact sheetPartition_twist_add_le_mul_sq s d hJ p q

/-- Logarithmic form of (I.5), with twice the log partition of a single
ordinary copy as the normalization. -/
theorem log_sheetPartition_twist_add_le (hJ : 0 ≤ J) (p q : E → Bool) :
    Real.log (sheetPartition s d J p 0 0) + Real.log (sheetPartition s d J q 0 0) ≤
      Real.log (sheetPartition s d J (fun e => p e ^^ q e) 0 0) + 2 * fieldLogZ s d J 0 := by
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_add,
    Real.exp_log (sheetPartition_pos s d J p 0 0),
    Real.exp_log (sheetPartition_pos s d J q 0 0),
    Real.exp_log (sheetPartition_pos s d J (fun e => p e ^^ q e) 0 0)]
  exact sheetPartition_twist_add_le s d hJ p q

end TFIMCKG
