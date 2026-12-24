module

public import TFIMCKG.NewResults.Flags.Moments

/-!
# Unions of independent rounds of flags

Appendix J.3.3, p. 124, L5015. A set is completely closed in a union
exactly when it is completely closed in each of the two rounds.
-/

public section
namespace TFIMCKG
open Finset

variable {R : Type}

private theorem sup_allValue_false (S : Finset R) (u v : R → Bool) :
    orderedFKAllValue S false (u ⊔ v) ↔
      orderedFKAllValue S false u ∧ orderedFKAllValue S false v := by
  have hs (x y : Bool) : x ⊔ y = false ↔ x = false ∧ y = false := sup_eq_bot_iff
  simp only [orderedFKAllValue, Pi.sup_apply, hs, forall_and]

variable [Fintype R] [DecidableEq R]

private theorem bernoulliProductMass_sup_moment (p q : R → ℝ) (S : Finset R) :
    orderedMeasuredEventMass
      (fun a : (R → Bool) × (R → Bool) => bernoulliProductMass p a.1 * bernoulliProductMass q a.2)
      (fun a => orderedFKAllValue S false (a.1 ⊔ a.2)) =
      ∏ i ∈ S, bernoulliBitMass (1 - (1 - p i) * (1 - q i)) false := by
  have hb (x y : ℝ) : bernoulliBitMass (1 - (1 - x) * (1 - y)) false =
      bernoulliBitMass x false * bernoulliBitMass y false := by simp [bernoulliBitMass]
  simp_rw [hb]
  rw [prod_mul_distrib, ← bernoulliProductMass_allValue, ← bernoulliProductMass_allValue]
  simp only [orderedMeasuredEventMass, Fintype.sum_prod_type, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases hu : orderedFKAllValue S false u <;> by_cases hv : orderedFKAllValue S false v <;>
    simp [sup_allValue_false, hu, hv]

/-- Combining independent rounds multiplies the sitewise failure probabilities. -/
theorem bernoulliProductMass_sup (p q : R → ℝ) (F : (R → Bool) → ℝ) :
    (∑ z, bernoulliProductMass (fun i => 1 - (1 - p i) * (1 - q i)) z * F z) =
      ∑ u, bernoulliProductMass p u * ∑ v, bernoulliProductMass q v * F (u ⊔ v) := by
  have h := sum_flag_eq_bernoulliProductMass _ (fun a : (R → Bool) × (R → Bool) => a.1 ⊔ a.2)
    (fun i => 1 - (1 - p i) * (1 - q i)) false (bernoulliProductMass_sup_moment p q) F
  simpa only [Fintype.sum_prod_type, mul_sum, mul_assoc] using h.symm

theorem bernoulliProductMass_two_rounds (p : ℝ) (F : (R → Bool) → ℝ) :
    (∑ z, bernoulliProductMass (fun _ => 1 - (1 - p)^2) z * F z) =
      ∑ u, bernoulliProductMass (fun _ => p) u *
        ∑ v, bernoulliProductMass (fun _ => p) v * F (u ⊔ v) := by
  simpa only [pow_two] using bernoulliProductMass_sup (fun _ => p) (fun _ => p) F

theorem bernoulliProductMass_four_rounds (p : ℝ) (F : (R → Bool) → ℝ) :
    (∑ z, bernoulliProductMass (fun _ => 1 - (1 - p)^4) z * F z) =
      ∑ u, bernoulliProductMass (fun _ => p) u *
        ∑ v, bernoulliProductMass (fun _ => p) v *
          ∑ w, bernoulliProductMass (fun _ => p) w *
            ∑ z, bernoulliProductMass (fun _ => p) z * F (u ⊔ v ⊔ w ⊔ z) := by
  have he : 1 - (1 - p)^4 = 1 - (1 - (1 - (1 - p)^2))^2 := by
    rw [sub_sub_cancel, ← pow_mul]
  rw [he, bernoulliProductMass_two_rounds]
  simp_rw [bernoulliProductMass_two_rounds, sup_assoc]

end TFIMCKG
