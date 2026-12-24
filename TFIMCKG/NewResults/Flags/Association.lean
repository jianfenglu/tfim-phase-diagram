module

public import TFIMCKG.OrderedFKMeshMoments
public import TFIMCKG.NewResults.Currents.Promotion
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Positive association for site flags

Appendix J.3.3, L5017. Product weights satisfy the lattice condition
with equality even at parameters zero and one. Increasing requirements
in a single round can overlap on any number of rods.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R : Type} [Fintype R] {p : R → ℝ}

theorem bernoulliProductMass_lattice (p : R → ℝ) (a b : R → Bool) :
    bernoulliProductMass p a * bernoulliProductMass p b =
      bernoulliProductMass p (a ⊓ b) * bernoulliProductMass p (a ⊔ b) := by
  unfold bernoulliProductMass
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  simp only [Pi.inf_apply,Pi.sup_apply]
  rcases le_total (a r) (b r) with h | h
  · rw [inf_eq_left.mpr h,sup_eq_right.mpr h]
  · rw [inf_eq_right.mpr h,sup_eq_left.mpr h,mul_comm]

theorem bernoulliProductMass_assoc (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {A B : (R → Bool) → Prop} (ha : Monotone A) (hb : Monotone B) :
    orderedMeasuredEventMass (bernoulliProductMass p) A *
    orderedMeasuredEventMass (bernoulliProductMass p) B ≤
    orderedMeasuredEventMass (bernoulliProductMass p) (fun x => A x ∧ B x) := by
  let μ := bernoulliProductMass p
  have hn := bernoulliProductMass_nonneg p hp
  let f (D : (R → Bool) → Prop) (x) := if D x then μ x else 0
  have hf (D) : 0 ≤ f D := fun x => ite_nonneg (hn x) le_rfl
  have ht : (∑ x, f A x) * ∑ x, f B x ≤
      (∑ x, μ x) * ∑ x, f (fun x => A x ∧ B x) x := by
    refine four_functions_theorem_univ _ _ _ _ (hf A) (hf B) hn (hf _) ?_
    intro x y
    by_cases hx : A x
    · by_cases hy : B y
      · have hc : A (x ⊔ y) ∧ B (x ⊔ y) :=
          ⟨ha (show x ≤ x ⊔ y from le_sup_left) hx,hb (show y ≤ x ⊔ y from le_sup_right) hy⟩
        simp only [f,ite_eq_left hx,ite_eq_left hy,ite_eq_left hc]
        exact (bernoulliProductMass_lattice _ _ _).le
      rw [show f B y = 0 from ite_eq_right hy,mul_zero]
      exact mul_nonneg (hn _) (hf (fun x => A x ∧ B x) (x ⊔ y))
    rw [show f A x = 0 from ite_eq_right hx,zero_mul]
    exact mul_nonneg (hn _) (hf (fun x => A x ∧ B x) (x ⊔ y))
  rw [show (∑ x, μ x) = 1 from bernoulliProduct_totalMass p,one_mul] at ht
  exact ht

theorem bernoulliProductMass_all {I : Type} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    {A : I → (R → Bool) → Prop} {s : Finset I} (ha : ∀ i ∈ s, Monotone (A i)) :
    (∏ i ∈ s, orderedMeasuredEventMass (bernoulliProductMass p) (A i)) ≤
      orderedMeasuredEventMass (bernoulliProductMass p) (fun x => ∀ i ∈ s, A i x) := by
  induction s using Finset.induction_on with
  | empty => simp [orderedMeasuredEventMass,bernoulliProduct_totalMass]
  | @insert i s hi ih =>
    rw [prod_insert hi]
    simp only [forall_mem_insert]
    simp only [forall_mem_insert] at ha
    have hn := bernoulliProductMass_nonneg p hp
    refine (mul_le_mul_of_nonneg_left (ih ha.2)
      (orderedMeasuredEventMass_nonneg _ hn _)).trans ?_
    exact bernoulliProductMass_assoc hp ha.1 (fun _ _ h h₁ j hj => ha.2 j hj h (h₁ j hj))

end TFIMCKG
