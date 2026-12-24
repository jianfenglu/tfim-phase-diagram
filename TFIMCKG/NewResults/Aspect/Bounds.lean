module

public import TFIMCKG.OrderedFiniteContourCost

/-!
# Bounds on the tails of a finite counting statistic

Appendix J.2.2, p. 120, L4888–4897. These estimates use the ordinary
finite event mass. The upper tail only needs bounds at even thresholds.
-/

public section
namespace TFIMCKG

variable {X : Type} [Fintype X] {μ : X → ℝ}

/-- Markov's bound for the lower tail from the mean of `2⁻ᵐ`. -/
theorem orderedMeasuredEventMass_lt_le_exp_mul_half_pow (hμ : ∀ x, 0 ≤ μ x)
    (m : X → ℕ) (t : ℝ) :
    orderedMeasuredEventMass μ (fun x => (m x : ℝ) < t) ≤
      Real.exp t * ∑ x, μ x * (1/2 : ℝ) ^ m x := by
  rw [orderedMeasuredEventMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hx := hμ x
  by_cases h : (m x : ℝ) < t
  · rw [ite_eq_left h]
    have hp : (2:ℝ) ^ m x ≤ Real.exp t := by
      have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
      refine (pow_le_pow_left₀ (by norm_num) h2 (m x)).trans ?_
      rw [← Real.exp_nat_mul, mul_one]
      exact Real.exp_le_exp.mpr h.le
    calc
      μ x = (2:ℝ) ^ m x * (μ x * (1/2 : ℝ) ^ m x) := by
        rw [mul_left_comm, ← mul_pow]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  · rw [ite_eq_right h]
    positivity

/-- Round the real cutoff down to an even integer, retaining at least
one quarter of the cutoff as the exponent in the geometric estimate. -/
theorem orderedMeasuredEventMass_gt_le_exp_of_geometric (hμ : ∀ x, 0 ≤ μ x)
    (m : X → ℕ) {D t : ℝ} (hD : 0 ≤ D) (hD₁ : D ≤ 1) (ht : 4 ≤ t)
    (h : ∀ j : ℕ, orderedMeasuredEventMass μ (fun x => 2*j ≤ m x) ≤ 2*(1-D)^j) :
    orderedMeasuredEventMass μ (fun x => t < (m x : ℝ)) ≤
      2 * Real.exp (-(t/4 * D)) := by
  let j := ⌊t/2⌋₊
  have hj : 2 * (j:ℝ) ≤ t := by
    have hf : (j:ℝ) ≤ t / 2 := Nat.floor_le (by linarith only [ht])
    linarith only [hf]
  have hj' : t/4 ≤ (j:ℝ) := by
    have hf : t / 2 < (j:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hf,ht]
  refine (orderedMeasuredEventMass_mono μ hμ (B := fun x => 2*j ≤ m x) ?_).trans
    ((h j).trans ?_)
  · intro x hx
    exact_mod_cast hj.trans hx.le
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (pow_le_pow_left₀ (sub_nonneg.mpr hD₁) (Real.one_sub_le_exp_neg D) j).trans ?_
    rw [← Real.exp_nat_mul, mul_neg, Real.exp_le_exp]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hj' hD)

/-- The closed interval contains everything missed by the two strict tails. -/
theorem orderedMeasuredEventMass_interval_ge (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1) (m : X → ℕ) (s t : ℝ) :
    1 - orderedMeasuredEventMass μ (fun x => (m x : ℝ) < s) -
      orderedMeasuredEventMass μ (fun x => t < (m x : ℝ)) ≤
        orderedMeasuredEventMass μ (fun x => s ≤ (m x : ℝ) ∧ (m x : ℝ) ≤ t) := by
  rw [sub_le_iff_le_add, sub_le_iff_le_add, ← hs]
  simp only [orderedMeasuredEventMass, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hl : (m x : ℝ) < s
  · rw [ite_eq_left hl, ite_eq_right (fun h => hl.not_ge h.1)]
    have hx := hμ x
    split <;> simp [hx]
  rw [ite_eq_right hl, add_zero]
  by_cases hu : t < (m x : ℝ)
  · rw [ite_eq_left hu, ite_eq_right (fun h => hu.not_ge h.2), zero_add]
  rw [ite_eq_right hu, ite_eq_left (And.intro (le_of_not_gt hl) (le_of_not_gt hu)), add_zero]

end TFIMCKG
