module

public import TFIMCKG.NewResults.Skeleton.Inverse

/-!
# The charged skeleton and its thinning law

Appendix J.2.1, p. 119, L4866–4879. The coefficients of the inverse
transform are nonnegative because the signed partition on every
induced complement is positive. The normalizer is the ordinary sum of
parity weights on the original graph.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V) (J : E → ℝ) (p : E → Bool)

/-- Unnormalized inverse thinning weight of a fixed family of edge masks. -/
def skeletonWeight (F : Finset (E → Bool)) : ℝ :=
  2 ^ F.card * ∑ Q, if F ⊆ chargedShapes s d Q p then
    cycleMass s d J Q * (-1 : ℝ) ^ (chargedShapes s d Q p \ F).card else 0

private theorem charge_sign (Q : E → Bool) :
    (-1 : ℝ) ^ (chargedShapes s d Q p).card = simonChar false (seamCharge Q p) := by
  rw [card_chargedShapes,seamCharge_eq_chargedCount s d]
  generalize chargedCount s d Q p = n
  induction n with
  | zero => simp [simonChar_zero]
  | succ n ih => rw [pow_succ,Nat.cast_succ,simonChar_add,simonChar_one,ih]; rfl

/-- Product formula (J.3) before division by the parity partition. -/
theorem skeletonWeight_eq {R : E → Bool} {F : Finset (E → Bool)}
    (hF : F ⊆ chargedShapes s d R p) :
    skeletonWeight s d J p F = (∏ P ∈ F, 2 * cycleMass s d J P) *
      ∑ Q, cycleMass s d (sheetSign p * simonInsideWeight s d (shapeFree s d F) J) Q := by
  rw [skeletonWeight,sum_cycleMass_chargedShapes_prod s d J p F (fun T => (-1 : ℝ)^T.card)
    hF,Finset.prod_mul_distrib,Finset.prod_const,mul_assoc]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun Q _ => ?_))
  rw [cycleMass_signed,charge_sign,mul_comm]

theorem skeletonWeight_zero {F : Finset (E → Bool)} (h : ∀ R, ¬ F ⊆ chargedShapes s d R p) :
    skeletonWeight s d J p F = 0 := by
  simp [skeletonWeight,h]

theorem skeletonWeight_nonneg (hJ : 0 ≤ J) (F) : 0 ≤ skeletonWeight s d J p F := by
  by_cases he : ∃ R, F ⊆ chargedShapes s d R p
  · obtain ⟨R,hR⟩ := he
    rw [skeletonWeight_eq s d J p hR]
    exact mul_nonneg (Finset.prod_nonneg fun P _ =>
      mul_nonneg (by norm_num) (cycleMass_nonneg s d J hJ P)) (sum_cycleMass_pos _ _ _).le
  · rw [skeletonWeight_zero s d J p (not_exists.mp he)]

theorem sum_skeletonWeight_mul (f : Finset (E → Bool) → ℝ) :
    ∑ F, skeletonWeight s d J p F * f F =
      ∑ Q, cycleMass s d J Q * undoThinning f (chargedShapes s d Q p) := by
  simp only [skeletonWeight,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [undoThinning,Finset.mul_sum]
  have he : (Finset.univ.filter fun F => F ⊆ chargedShapes s d Q p) =
      (chargedShapes s d Q p).powerset := by ext; simp
  rw [← he,Finset.sum_filter]
  refine Finset.sum_congr rfl fun F _ => ?_
  split <;> ring

/-- The distribution of the actual charged shapes is that of an
independent fair thinning of the skeleton, for all observables. -/
theorem skeletonWeight_thinning (f : Finset (E → Bool) → ℝ) :
    ∑ F, skeletonWeight s d J p F * fairSubsets f F =
      ∑ Q, cycleMass s d J Q * f (chargedShapes s d Q p) := by
  simp only [sum_skeletonWeight_mul,undoThinning_fairSubsets]

theorem sum_skeletonWeight :
    ∑ F, skeletonWeight s d J p F = ∑ Q, cycleMass s d J Q := by
  simpa only [fairSubsets_one,mul_one] using skeletonWeight_thinning s d J p (fun _ => 1)

/-- Fixed-inclusion identity for the complete residual skeleton.
The test f may depend on every shape retained outside F. -/
theorem skeletonWeight_after_inclusion {R : E → Bool} {F : Finset (E → Bool)}
    (hF : F ⊆ chargedShapes s d R p) (f : Finset (E → Bool) → ℝ) :
    (∑ T, if F ⊆ T then skeletonWeight s d J p T * f (T \ F) else 0) =
      (∏ P ∈ F, 2 * cycleMass s d J P) *
        ∑ T, skeletonWeight s d (simonInsideWeight s d (shapeFree s d F) J) p T * f T := by
  have he := sum_skeletonWeight_mul s d J p (fun T => if F ⊆ T then f (T \ F) else 0)
  simp only [undoThinning_inclusion,mul_ite,mul_zero] at he
  rw [he,Finset.prod_mul_distrib,Finset.prod_const,mul_assoc,sum_skeletonWeight_mul]
  rw [← sum_cycleMass_chargedShapes_prod s d J p F (undoThinning f) hF,Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  split <;> ring

end TFIMCKG
