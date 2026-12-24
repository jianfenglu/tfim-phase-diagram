module

public import TFIMCKG.NewResults.Skeleton.Law

/-!
# Normalized skeleton probabilities and ordinary completion

Appendix J.2.1, L4866–4879. Conditioning on inclusion is different
from conditioning on the exact family. Only the former leaves a fresh
skeleton on the induced complement. For the latter we use the ordinary
conditional law to complete an exact thinned family.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V) (J : E → ℝ) (p : E → Bool)

def skeletonMass (F : Finset (E → Bool)) :=
  skeletonWeight s d J p F / ∑ Q, cycleMass s d J Q

theorem skeletonMass_nonneg (hJ : 0 ≤ J) (F) : 0 ≤ skeletonMass s d J p F :=
  div_nonneg (skeletonWeight_nonneg _ _ _ _ hJ F) (sum_cycleMass_pos _ _ _).le

theorem sum_skeletonMass : ∑ F, skeletonMass s d J p F = 1 := by
  unfold skeletonMass
  rw [← Finset.sum_div,sum_skeletonWeight,div_self (sum_cycleMass_pos _ _ _).ne']

theorem skeletonMass_eq {R : E → Bool} {F : Finset (E → Bool)}
    (hF : F ⊆ chargedShapes s d R p) :
    skeletonMass s d J p F = (∏ P ∈ F, 2 * cycleMass s d J P) *
      (∑ Q, cycleMass s d (sheetSign p * simonInsideWeight s d (shapeFree s d F) J) Q) /
        ∑ Q, cycleMass s d J Q := by
  rw [skeletonMass,skeletonWeight_eq s d J p hF]

theorem skeletonMass_thinning (f : Finset (E → Bool) → ℝ) :
    ∑ F, skeletonMass s d J p F * fairSubsets f F =
      (∑ Q, cycleMass s d J Q * f (chargedShapes s d Q p)) / ∑ Q, cycleMass s d J Q := by
  simp only [skeletonMass,div_mul_eq_mul_div,← Finset.sum_div,skeletonWeight_thinning]

theorem skeletonMass_inclusion {R : E → Bool} {F : Finset (E → Bool)}
    (hF : F ⊆ chargedShapes s d R p) :
    orderedMeasuredEventMass (skeletonMass s d J p) (fun T => F ⊆ T) =
    (∏ P ∈ F, 2 * cycleMass s d J P) *
      (∑ Q, cycleMass s d (simonInsideWeight s d (shapeFree s d F) J) Q) /
        ∑ Q, cycleMass s d J Q := by
  have h := skeletonWeight_after_inclusion s d J p hF (fun _ => 1)
  simp only [mul_one,sum_skeletonWeight] at h
  rw [← h,Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases ht : F ⊆ T <;> simp [skeletonMass,ht]

/-- The fixed-inclusion complement law without any denominator for the event. -/
theorem skeletonMass_fresh {R : E → Bool} {F : Finset (E → Bool)}
    (hF : F ⊆ chargedShapes s d R p) (f : Finset (E → Bool) → ℝ) :
    (∑ T, if F ⊆ T then skeletonMass s d J p T * f (T \ F) else 0) =
      orderedMeasuredEventMass (skeletonMass s d J p) (fun T => F ⊆ T) *
        ∑ T, skeletonMass s d (simonInsideWeight s d (shapeFree s d F) J) p T * f T := by
  have he : (∑ T, if F ⊆ T then skeletonMass s d J p T * f (T \ F) else 0) =
      (∑ T, if F ⊆ T then skeletonWeight s d J p T * f (T \ F) else 0) /
        ∑ Q, cycleMass s d J Q := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases ht : F ⊆ T <;> simp [skeletonMass,ht,div_mul_eq_mul_div]
  rw [he,skeletonWeight_after_inclusion s d J p hF,skeletonMass_inclusion s d J p hF]
  simp only [skeletonMass,div_mul_eq_mul_div,← Finset.sum_div]
  rw [mul_assoc _ (∑ Q, cycleMass s d _ Q),mul_div_cancel₀ _ (sum_cycleMass_pos s d (simonInsideWeight s d (shapeFree s d F) J)).ne']

/-- Conditional mean for exact thinned shapes. The value at zero mass is immaterial. -/
def completeShapes (f : (E → Bool) → ℝ) (F : Finset (E → Bool)) :=
  (∑ Q, if chargedShapes s d Q p = F then cycleMass s d J Q * f Q else 0) /
    orderedMeasuredEventMass (cycleMass s d J) (fun Q => chargedShapes s d Q p = F)

theorem skeletonMass_completion (hJ : 0 ≤ J) (f : (E → Bool) → ℝ) :
    ∑ F, skeletonMass s d J p F * fairSubsets (completeShapes s d J p f) F =
      (∑ Q, cycleMass s d J Q * f Q) / ∑ Q, cycleMass s d J Q := by
  rw [skeletonMass_thinning]
  congr 1
  let C (Q) := chargedShapes s d Q p
  rw [← Finset.sum_fiberwise Finset.univ C,← Finset.sum_fiberwise Finset.univ C
    (fun Q => cycleMass s d J Q * f Q)]
  refine Finset.sum_congr rfl fun F _ => ?_
  let T := Finset.univ.filter fun Q => C Q = F
  have h : ∑ Q ∈ T, cycleMass s d J Q * completeShapes s d J p f (C Q) =
      (∑ Q ∈ T, cycleMass s d J Q) * completeShapes s d J p f F := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun Q hQ => by rw [(Finset.mem_filter.mp hQ).2]
  rw [h]
  have hmass : orderedMeasuredEventMass (cycleMass s d J)
      (fun Q => chargedShapes s d Q p = F) = ∑ Q ∈ T, cycleMass s d J Q := by
    rw [show T = Finset.univ.filter fun Q => C Q = F from rfl,Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases ht : C Q = F <;> simp [show chargedShapes s d Q p = C Q from rfl,ht]
  unfold completeShapes
  rw [hmass,← Finset.sum_filter]
  by_cases hT : ∑ Q ∈ T, cycleMass s d J Q = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun Q (_ : Q ∈ T) => cycleMass_nonneg s d J hJ Q)).mp hT
    rw [hT,zero_mul]
    exact (Finset.sum_eq_zero fun Q hQ => by rw [hz Q hQ,zero_mul]).symm
  exact mul_div_cancel₀ _ hT

end TFIMCKG
