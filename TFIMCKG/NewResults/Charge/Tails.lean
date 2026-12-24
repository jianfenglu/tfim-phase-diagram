module

public import TFIMCKG.NewResults.Charge.Explore
public import TFIMCKG.NewResults.Mask.Signed

/-!
# Geometric tail for components of nonzero total charge

Appendix I.6.1, p. 115, L4749–4753. The signed partition ratio is
the mean of the parity character of the component count. At the first
charged component this character changes sign, and the residual signed
partition is positive. Bond comparison then bounds each successive tail.
-/

public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} [Fintype E] [Fintype V] (s d : E → V) {J K : E → ℝ}

private theorem chargeSum_tail (J : E → ℝ) (p : E → Bool) (k : ℕ) :
    chargeSum s d J p (fun n => if k ≤ n then 1 else 0) =
      orderedMeasuredEventMass (cycleMass s d J) (fun Q => k ≤ chargedCount s d Q p) := by
  refine Finset.sum_congr rfl fun Q _ => ?_
  dsimp only
  split_ifs <;> simp

private theorem chargeSum_const_mul (J : E → ℝ) (p : E → Bool) (c : ℝ) (f : ℕ → ℝ) :
    chargeSum s d J p (fun n => c * f n) = c * chargeSum s d J p f := by
  simp only [chargeSum,mul_assoc,Finset.mul_sum]

variable [DecidableEq V]

theorem signedRatio_le_one (hJ : 0 ≤ J) (p : E → Bool) : signedRatio s d J p ≤ 1 :=
  Real.exp_le_one_iff.mpr (sub_nonpos.mpr (fieldLogZ_signed_le s d hJ
    (fun e => (abs_sheetSign p e).le)))

theorem signedRatio_antitone (hK : 0 ≤ K) (hKJ : K ≤ J) (p : E → Bool) :
    signedRatio s d J p ≤ signedRatio s d K p :=
  Real.exp_le_exp.mpr (fieldLogZ_signed_ratio_antitone s d hK hKJ
    (fun e => (abs_sheetSign p e).le))

private theorem chargeSum_sign (J : E → ℝ) (p : E → Bool) :
    chargeSum s d J p (fun n => simonChar false n) =
      signedRatio s d J p * ∑ Q, cycleMass s d J Q := by
  rw [signedRatio_mul_sum]
  simp only [chargeSum,seamCharge_eq_chargedCount s d]

/-- The signed partition is a lower bound on the mass with no charged component. -/
theorem signedRatio_mul_sum_le_uncharged (hJ : 0 ≤ J) (p : E → Bool) :
    signedRatio s d J p * ∑ Q, cycleMass s d J Q ≤
      orderedMeasuredEventMass (cycleMass s d J) (fun Q => chargedCount s d Q p = 0) := by
  have h : chargeSum s d J p (fun n => simonChar false n) ≤
      chargeSum s d J p (fun n => if n = 0 then 1 else 0) := by
    refine chargeSum_le_of_shift s d p _ _ hJ (by simp [simonChar_zero]) ?_
    intro K _ _
    have hK : 0 ≤ chargeSum s d K p (fun n => simonChar false n) := by
      rw [chargeSum_sign]
      exact (mul_pos (Real.exp_pos _) (sum_cycleMass_pos s d K)).le
    simpa [chargeSum,simonChar_add,simonChar_one,spin] using hK
  rw [chargeSum_sign] at h
  refine h.trans_eq (Finset.sum_congr rfl fun Q _ => ?_)
  dsimp only
  split_ifs <;> simp

theorem chargedCount_tail_one (hJ : 0 ≤ J) (p : E → Bool) :
    orderedMeasuredEventMass (cycleMass s d J) (fun Q => 1 ≤ chargedCount s d Q p) ≤
      (1 - signedRatio s d J p) * ∑ Q, cycleMass s d J Q := by
  rw [sub_mul,one_mul,le_sub_iff_add_le]
  refine (add_le_add le_rfl (signedRatio_mul_sum_le_uncharged s d hJ p)).trans_eq ?_
  rw [orderedMeasuredEventMass,orderedMeasuredEventMass,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  cases chargedCount s d Q p <;> simp

/-- Count components whose aggregate seam parity is odd. -/
theorem chargedCount_tail (hJ : 0 ≤ J) (p : E → Bool) (k : ℕ) :
    orderedMeasuredEventMass (cycleMass s d J) (fun Q => k ≤ chargedCount s d Q p) ≤
      (1 - signedRatio s d J p)^k * ∑ Q, cycleMass s d J Q := by
  induction k generalizing J with
  | zero => simp [orderedMeasuredEventMass]
  | succ k ih =>
    have h : chargeSum s d J p (fun n => if k+1 ≤ n then 1 else 0) ≤
        chargeSum s d J p (fun n =>
          (1 - signedRatio s d J p)^k * (if 1 ≤ n then 1 else 0)) := by
      refine chargeSum_le_of_shift s d p _ _ hJ (by simp) ?_
      intro K hK hKJ
      have hk (n : ℕ) : k + 1 ≤ 1 + n ↔ k ≤ n := by omega
      have hn (n : ℕ) : 1 ≤ 1 + n := by omega
      simp only [hk,hn,↓reduceIte,mul_one,chargeSum_tail]
      rw [chargeSum,← Finset.mul_sum]
      refine (ih hK).trans (mul_le_mul_of_nonneg_right ?_ (sum_cycleMass_pos s d K).le)
      exact pow_le_pow_left₀ (sub_nonneg.mpr (signedRatio_le_one s d hK p))
        (sub_le_sub_left (signedRatio_antitone s d hK hKJ p) _) k
    rw [chargeSum_tail,chargeSum_const_mul,chargeSum_tail] at h
    rw [pow_succ,mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (chargedCount_tail_one s d hJ p)
      (pow_nonneg (sub_nonneg.mpr (signedRatio_le_one s d hJ p)) _))

end TFIMCKG
