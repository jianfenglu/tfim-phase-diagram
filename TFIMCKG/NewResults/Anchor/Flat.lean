module

public import TFIMCKG.NewResults.Seams.Cost
public import TFIMCKG.NewResults.Integer.Rectangle
public import TFIMCKG.OrderedFKMeshMoments

/-!
# Two flat directions at once

Appendix J.8.2, L5298–5305. The two events test the same physical FK
support. Positive association controls their intersection. Separately,
one can remove an event of small first-parity mass from the joint law
of a parity graph and the ordinary, independent tanh coins.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E : Type} (s d : E → V)

/-- Neither coordinate twist has any obstruction on U. -/
def FlatBoth (p q U : E → Bool) :=
  (∃ x, fkTwistCompatible s d p U x) ∧ (∃ x, fkTwistCompatible s d q U x)

variable [Fintype E] {J : E → ℝ}

theorem signedRatio_mul_le_flatBoth [Fintype V] [DecidableEq V] (hJ : 0 ≤ J) (p q : E → Bool) :
    signedRatio s d J p * signedRatio s d J q ≤
      fkFreeAverage s d J (fun U => if FlatBoth s d p q U then 1 else 0) := by
  let f (r U : E → Bool) : ℝ := if ∃ x, fkTwistCompatible s d r U x then 1 else 0
  have hf (r U : E → Bool) : 0 ≤ f r U := ite_nonneg zero_le_one le_rfl
  have hm (r : E → Bool) : Antitone (f r) := by
    intro U T h
    unfold f
    split
    next ht => rw [ite_eq_left (fkTwistCompatible_antitone s d r h ht)]
    exact ite_nonneg zero_le_one le_rfl
  have he : (fun U => if FlatBoth s d p q U then (1:ℝ) else 0) = f p * f q := by
    funext U
    rw [Pi.mul_apply]
    by_cases h : ∃ x, fkTwistCompatible s d p U x <;> simp [FlatBoth,f,h]
  rw [he,signedRatio,signedRatio,exp_fieldLogZ_twist_sub_eq_fkFreeAverage,
    exp_fieldLogZ_twist_sub_eq_fkFreeAverage]
  exact fkFreeAverage_mul_le_of_antitone s d hJ (hf p) (hf q) (hm p) (hm q)

omit [Fintype E] in
theorem tanh_mem_Icc_of_nonneg (hJ : 0 ≤ J) (e : E) :
    (Real.tanh ∘ J) e ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨?_,(Real.tanh_lt_one _).le⟩
  rw [Function.comp_apply,Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (hJ e)) (Real.cosh_pos _).le

/-- The second coordinate of the event is the entire union, with all coins. -/
def augmentedParityMass (J : E → ℝ) (F : (E → Bool) → (E → Bool) → Prop) :=
  (∑ P, cycleMass s d J P * ∑ ω, bernoulliProductMass (Real.tanh ∘ J) ω *
    (if F P (P ⊔ ω) then 1 else 0)) / ∑ P, cycleMass s d J P

theorem augmentedParityMass_remove [Fintype V] (hJ : 0 ≤ J) (F G : (E → Bool) → Prop) :
    augmentedParityMass s d J (fun _ U => G U) -
      orderedMeasuredEventMass (cycleMass s d J) (fun P => ¬ F P) /
        (∑ P, cycleMass s d J P) ≤
      augmentedParityMass s d J (fun P U => F P ∧ G U) := by
  rw [augmentedParityMass,augmentedParityMass,← sub_div,orderedMeasuredEventMass,
    ← sum_sub_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun P _ => ?_) (sum_cycleMass_pos _ _ _).le
  by_cases hp : F P
  · simp [hp]
  simp only [hp,not_false_eq_true,↓reduceIte,false_and,mul_zero,sum_const_zero,sub_nonpos]
  refine mul_le_of_le_one_right (cycleMass_nonneg _ _ _ hJ P) ?_
  refine le_trans (sum_le_sum fun ω _ => mul_le_of_le_one_right
    (bernoulliProductMass_nonneg _ (tanh_mem_Icc_of_nonneg hJ) ω)
      (show (if G (P ⊔ ω) then (1:ℝ) else 0) ≤ 1 by split <;> norm_num)) ?_
  exact (bernoulliProduct_totalMass _).le

end TFIMCKG
