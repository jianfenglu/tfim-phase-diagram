module

public import TFIMCKG.NewResults.Skeleton.Admissible
public import TFIMCKG.NewResults.Skeleton.Localization

/-!
# Fresh residual families for a prescribed tuple

Appendix J.2.4, L4914. Express the restriction before dividing by
the probability of inclusion. This also handles impossible tuples.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

def FreshResidual (μ : Finset X → ℝ) (F : Finset X) (ν : Finset X → ℝ) : Prop :=
  ∀ f : Finset X → ℝ, (∑ T, if F ⊆ T then μ T * f (T \ F) else 0) =
    orderedMeasuredEventMass μ (fun T => F ⊆ T) * ∑ T, ν T * f T

theorem skeletonMass_freshResidual {V E : Type} [Fintype V] [Fintype E]
    [inst : DecidableEq E] (s d : E → V) (J : E → ℝ) (p : E → Bool)
    (F : Finset (E → Bool)) :
    FreshResidual (skeletonMass s d J p) F
      (skeletonMass s d (simonInsideWeight s d (shapeFree s d F) J) p) := by
  rw [Subsingleton.elim inst (fun a b : E => Classical.propDecidable (a = b))]
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  intro f
  by_cases h : ∃ Q, F ⊆ chargedShapes s d Q p
  · obtain ⟨Q,hQ⟩ := h
    exact skeletonMass_fresh s d J p hQ f
  have hz (T) (ht : F ⊆ T) : skeletonMass s d J p T = 0 := by
    by_contra hn
    exact h ⟨_,ht.trans (compatibleShapes_of_mass_ne_zero hn).subset⟩
  rw [orderedMeasuredEventMass,Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases ht : F ⊆ T <;> simp [ht,hz]

def iidMass (μ : X → ℝ) (t : X × X) := μ t.1 * μ t.2

def containsTuple (F G : Finset X) (t : Finset X × Finset X) : Prop :=
  F ⊆ t.1 ∧ G ⊆ t.2

theorem FreshResidual.pair {μ ν ν' : Finset X → ℝ} {F G : Finset X}
    (hf : FreshResidual μ F ν) (hg : FreshResidual μ G ν')
    (f : Finset X × Finset X → ℝ) :
    (∑ t, if containsTuple F G t then iidMass μ t * f (t.1 \ F, t.2 \ G) else 0) =
      orderedMeasuredEventMass (iidMass μ) (containsTuple F G) *
        ∑ t : Finset X × Finset X, (ν t.1 * ν' t.2) * f t := by
  let a := orderedMeasuredEventMass μ (fun T => F ⊆ T)
  let b := orderedMeasuredEventMass μ (fun T => G ⊆ T)
  have he : orderedMeasuredEventMass (iidMass μ) (containsTuple F G) = a * b :=
    orderedMeasuredEventMass_pair μ _ _
  rw [he,Fintype.sum_prod_type,Fintype.sum_prod_type]
  let H (T : Finset X) := ∑ U, ν' U * f (T,U)
  calc
    _ = ∑ T, if F ⊆ T then μ T * (b * H (T \ F)) else 0 := by
      refine Finset.sum_congr rfl fun T _ => ?_
      have hj := hg (fun U => f (T \ F,U))
      change _ = b * H (T \ F) at hj
      rw [← hj,Finset.mul_sum,Finset.ite_sum_zero]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases ht : F ⊆ T <;> by_cases hu : G ⊆ U <;> simp [containsTuple,iidMass,ht,hu,mul_assoc]
    _ = a * ∑ T, ν T * (b * H T) := hf (fun T => b * H T)
    _ = _ := by
      rw [mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ => by
        rw [mul_left_comm]
        simp only [H,Finset.mul_sum,mul_assoc]

theorem FreshResidual.pair_tail {μ ν ν' : Finset X → ℝ} {F G : Finset X}
    (hf : FreshResidual μ F ν) (hg : FreshResidual μ G ν') (hμ : ∀ T, 0 ≤ μ T)
    (m : Finset X × Finset X → ℕ) (r : ℕ) {D : ℝ}
    (hb : (∑ t : Finset X × Finset X, (ν t.1 * ν' t.2) * (m t).choose r) ≤ D) :
    orderedMeasuredEventMass (iidMass μ) (fun t =>
      containsTuple F G t ∧ r ≤ m (t.1 \ F, t.2 \ G)) ≤
      orderedMeasuredEventMass (iidMass μ) (containsTuple F G) * D := by
  have hi (t : Finset X × Finset X) : 0 ≤ iidMass μ t := mul_nonneg (hμ _) (hμ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (orderedMeasuredEventMass_nonneg _ hi _))
  rw [← hf.pair hg (fun t => (m t).choose r)]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases ht : containsTuple F G t
  · simp only [ht,true_and,↓reduceIte]
    split
    next h =>
      exact le_mul_of_one_le_right (hi _) (by exact_mod_cast Nat.choose_pos h)
    exact mul_nonneg (hi _) (by positivity)
  simp [ht]

theorem FreshResidual.pair_cond_tail {μ ν ν' : Finset X → ℝ} {F G : Finset X}
    (hf : FreshResidual μ F ν) (hg : FreshResidual μ G ν') (hμ : ∀ T, 0 ≤ μ T)
    (m : Finset X × Finset X → ℕ) (r : ℕ) {D : ℝ}
    (hb : (∑ t : Finset X × Finset X, (ν t.1 * ν' t.2) * (m t).choose r) ≤ D)
    (hpos : 0 < orderedMeasuredEventMass (iidMass μ) (containsTuple F G)) :
    orderedMeasuredCondMass (iidMass μ) (containsTuple F G)
      (fun t => r ≤ m (t.1 \ F, t.2 \ G)) ≤ D := by
  rw [orderedMeasuredCondMass, div_le_iff₀ hpos,mul_comm]
  refine le_trans (le_of_eq ?_) (hf.pair_tail hg hμ m r hb)
  exact congrArg (orderedMeasuredEventMass _) (funext fun _ => propext and_comm)

end TFIMCKG
