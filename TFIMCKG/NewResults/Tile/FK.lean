module

public import TFIMCKG.NewResults.Anchor.Joint
public import TFIMCKG.NewResults.Tile.Dichotomy

/-!
# Decreasing FK tests on the four arms

Appendix J.8.1, L5287–5290. FK augmentation preserves any passage
already present. The probability of simultaneous failure therefore
has an upper bound in the parity graph. Its lower bound uses positive
association only in the FK law.
-/

public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E : Type} [Fintype E] [Fintype V]
  (s d : E → V) {J : E → ℝ}

theorem fkFreeAverage_failure_le [inst : DecidableEq E] (hJ : 0 ≤ J)
    (A B : (E → Bool) → Prop) (hA : Antitone A)
    (h : ∀ P, cycleMass s d J P ≠ 0 → A P → B P) :
    fkFreeAverage s d J (fun U => if A U then 1 else 0) ≤
      orderedMeasuredEventMass (cycleMass s d J) B / ∑ P, cycleMass s d J P := by
  rw [Subsingleton.elim inst (fun a b => Classical.propDecidable (a = b))]
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  rw [← cycleMass_augment_eq_fkFreeAverage s d hJ,orderedMeasuredEventMass]
  refine div_le_div_of_nonneg_right (sum_le_sum fun P _ => ?_) (sum_cycleMass_pos _ _ _).le
  by_cases hp : cycleMass s d J P = 0
  · simp [hp]
  split
  · refine mul_le_of_le_one_right (cycleMass_nonneg _ _ _ hJ _) ?_
    refine le_trans (sum_le_sum fun ω _ => mul_le_of_le_one_right
      (bernoulliProductMass_nonneg _ (tanh_mem_Icc_of_nonneg hJ) ω) ?_)
        (bernoulliProduct_totalMass _).le
    split <;> norm_num
  next hb =>
    have ht (ω : E → Bool) : ¬ A (P ⊔ ω) := fun ha => hb (h P hp (hA le_sup_left ha))
    simp [ht]

theorem fkFreeAverage_failures (hJ : 0 ≤ J) {I : Type} [Fintype I]
    (A : I → (E → Bool) → Prop) (hA : ∀ i, Antitone (A i)) :
    (∏ i, fkFreeAverage s d J (fun U => if A i U then 1 else 0)) ≤
      fkFreeAverage s d J (fun U => if ∀ i, A i U then 1 else 0) := by
  have test (F : (E → Bool) → Prop) (hF : Antitone F) :
      Antitone (fun U => if F U then (1:ℝ) else 0) := by
    intro U T hu
    dsimp only
    split
    next ht => rw [ite_eq_left (hF hu ht)]
    exact ite_nonneg zero_le_one le_rfl
  have ht (S : Finset I) :
      (∏ i ∈ S, fkFreeAverage s d J (fun U => if A i U then 1 else 0)) ≤
      fkFreeAverage s d J (fun U => if ∀ i ∈ S, A i U then 1 else 0) := by
    induction S using Finset.induction_on with
    | empty =>
      have hp := fkFreePartition_pos s d J hJ
      simp only [prod_empty,notMem_empty,false_implies,implies_true,ite_true,
        fkFreeAverage,mul_one]
      exact (div_self hp.ne').symm.le
    | @insert i S hi ih =>
      let B (U : E → Bool) := ∀ j ∈ S, A j U
      have hm : Antitone B := fun _ _ h h' j hj => hA j h (h' j hj)
      have h0 (F : (E → Bool) → Prop) : 0 ≤ (fun U => if F U then (1:ℝ) else 0) :=
        fun _ => ite_nonneg zero_le_one le_rfl
      have hn : 0 ≤ fkFreeAverage s d J (fun U => if A i U then 1 else 0) :=
        div_nonneg (sum_nonneg fun ω _ => mul_nonneg
          (fkFreeBondMarginal_nonneg s d _ hJ ω) (h0 (A i) _)) (fkFreePartition_pos s d _ hJ).le
      have he : (fun U => if ∀ j ∈ S, A j U then (1:ℝ) else 0) =
          (fun U => @ite ℝ (B U) (Classical.propDecidable _) 1 0) := by
        funext U
        by_cases h : B U <;> simp only [B] at h ⊢ <;> simp [h]
      rw [he] at ih
      rw [prod_insert hi]
      refine (mul_le_mul_of_nonneg_left ih hn).trans
        ((fkFreeAverage_mul_le_of_antitone s d hJ (h0 (A i)) (h0 B)
          (test _ (hA i)) (test _ hm)).trans_eq ?_)
      refine congrArg _ (funext fun U => ?_)
      by_cases ha : A i U <;> simp [ha,B]
  simpa only [mem_univ,forall_const] using ht univ

end TFIMCKG
