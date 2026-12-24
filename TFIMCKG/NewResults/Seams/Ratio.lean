module

public import TFIMCKG.NewResults.Seams.Pool
public import TFIMCKG.NewResults.Integer.Normalize

/-!
# Normalization of the two-seam switch

Appendix J.5, L5151–5159. A disjoint pair of deleted edge sets takes
one hyperbolic cosine factor away from each of the same edges on
both sides of the switch. The vertex sets are unchanged. The resulting
probability is a ratio of four spin partitions.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ) (A B : Set E)

theorem prod_cosh_delete_pair (hab : Disjoint A B) :
    (∏ e, Real.cosh (if e ∈ B then 0 else J e)) * (∏ e, Real.cosh (if e ∈ A then 0 else J e)) =
    (∏ e, Real.cosh (J e)) * ∏ e, Real.cosh (if e ∈ A ∪ B then 0 else J e) := by
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases ha : e ∈ A
  · simp [ha,Set.disjoint_left.mp hab ha]
  by_cases hb : e ∈ B <;> simp [ha,hb]

variable [Fintype V] [DecidableEq V]

def bondSeamInteraction :=
  fieldLogZ s d J 0 + fieldLogZ s d (fun e => if e ∈ A ∪ B then 0 else J e) 0 -
    (fieldLogZ s d (fun e => if e ∈ B then 0 else J e) 0 +
      fieldLogZ s d (fun e => if e ∈ A then 0 else J e) 0)

/-- The four-graph ratio in the high-temperature expansion. -/
theorem exp_neg_bondSeamInteraction (hab : Disjoint A B) :
    Real.exp (-bondSeamInteraction s d J A B) =
    ((∑ P, cycleMass s d (fun e => if e ∈ B then 0 else J e) P) *
      ∑ R, cycleMass s d (fun e => if e ∈ A then 0 else J e) R) /
    ((∑ P, cycleMass s d J P) *
      ∑ R, cycleMass s d (fun e => if e ∈ A ∪ B then 0 else J e) R) := by
  have hc : 0 < (Fintype.card (SpinConfig V) : ℝ) := by positivity
  have h (X Y : E → ℝ) :
      Real.exp (fieldLogZ s d X 0 + fieldLogZ s d Y 0) =
      ((Fintype.card (SpinConfig V):ℝ)^2 *
        ((∏ e, Real.cosh (X e)) * ∏ e, Real.cosh (Y e))) *
      ((∑ P, cycleMass s d X P) * ∑ R, cycleMass s d Y R) := by
    rw [Real.exp_add,exp_fieldLogZ_eq_sum_cycleMass,exp_fieldLogZ_eq_sum_cycleMass]
    ring
  rw [bondSeamInteraction,neg_sub,Real.exp_sub,h,h,prod_cosh_delete_pair J A B hab]
  exact mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hc.ne')
    (mul_ne_zero (prod_pos fun _ _ => Real.cosh_pos _).ne'
      (prod_pos fun _ _ => Real.cosh_pos _).ne'))

/-- The exact switch event with two parities and the pooled interior reserve. -/
theorem cycleMass_switch_probability (hab : Disjoint A B) :
    (∑ P, ∑ R, cycleMass s d J P *
      cycleMass s d (fun e => if e ∈ A ∪ B then 0 else J e) R *
      ∑ ω, reserveWeight J ω *
        (if SeamMovable s d A B P (P ⊔ R ⊔ ω) then 1 else 0)) /
    ((∑ P, cycleMass s d J P) *
      ∑ R, cycleMass s d (fun e => if e ∈ A ∪ B then 0 else J e) R) =
    Real.exp (-bondSeamInteraction s d J A B) := by
  rw [cycleMass_pair_switch,exp_neg_bondSeamInteraction s d J A B hab]

/-- If the first parity graph already supplies a reallocation by itself,
it remains possible after every completion of the interior support. -/
theorem cycleMass_self_switch_le (hJ : 0 ≤ J) (hab : Disjoint A B) :
    orderedMeasuredEventMass (cycleMass s d J) (fun P => SeamMovable s d A B P P) /
      (∑ P, cycleMass s d J P) ≤ Real.exp (-bondSeamInteraction s d J A B) := by
  let D := fun e => if e ∈ A ∪ B then 0 else J e
  have hD : 0 ≤ D := fun _ => ite_nonneg le_rfl (hJ _)
  have hd := sum_cycleMass_pos s d D
  rw [← cycleMass_switch_probability s d J A B hab,
    ← mul_div_mul_right _ _ hd.ne']
  refine div_le_div_of_nonneg_right ?_ (mul_pos (sum_cycleMass_pos _ _ _) hd).le
  rw [orderedMeasuredEventMass,sum_mul_sum]
  refine sum_le_sum fun P _ => sum_le_sum fun R _ => ?_
  have hp := mul_nonneg (cycleMass_nonneg s d J hJ P) (cycleMass_nonneg s d D hD R)
  split
  next h =>
    have hu (ω : E → Bool) : SeamMovable s d A B P (P ⊔ R ⊔ ω) := by
      obtain ⟨T,hT,ht,ha,hb⟩ := h
      exact ⟨T,hT,ht.trans (le_trans le_sup_left le_sup_left),ha,hb⟩
    simp only [ite_eq_left (hu _),mul_one,sum_reserveWeight]
    exact le_rfl
  rw [zero_mul]
  exact mul_nonneg hp (sum_nonneg fun _ _ => mul_nonneg (reserveWeight_nonneg _ _)
    (ite_nonneg zero_le_one le_rfl))

end TFIMCKG
