module
public import TFIMCKG.Unconditional.Gross.Convolution
public import TFIMCKG.ProductTensorNumber

/-! Conversion between the weight on the two binary Weyl labels and the
project's number operator. Each excited qubit contributes at most two bits. -/

public section
namespace TFIMCKG.Gross
open scoped BigOperators
variable {L : ℕ}

private theorem weight_le (z : ExcConfig (Site L)) (x : SpinConfig (Site L))
    (hx : ∀ i, z i = 0 → x i = false) :
    bitWeight x ≤ 3 ^ (excitationSites z).card := by
  have he : (3 : ℝ) ^ (excitationSites z).card =
      ∏ i, if z i ≠ 0 then (3 : ℝ) else 1 := by
    unfold excitationSites
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [he]
  refine Finset.prod_le_prod₀ (fun i _ => by split <;> norm_num) ?_
  intro i _
  by_cases hz : z i = 0
  · simp [hz, hx i hz]
  · cases hi : x i <;> norm_num [hi, hz]

private theorem damped_term (z : ExcConfig (Site L)) (x : SpinConfig (Site L) × SpinConfig (Site L))
    (hx : ∀ i, z i = 0 → x.1 i = false ∧ x.2 i = false) (u : ℝ) :
    (bitWeight x.1 * bitWeight x.2) *
      (u * Real.exp (-((excitationSites z).card * Real.log 3))) ^ 2 ≤ u^2 := by
  have h := mul_le_mul (weight_le z x.1 (fun i hi => (hx i hi).1))
    (weight_le z x.2 (fun i hi => (hx i hi).2)) (bitWeight_nonneg _) (by positivity)
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  field_simp

/-- Damping by three to the negative number of excited qubits ensures the
two-bit weighted norm is at most one. -/
theorem damped_mass
    (e : ExcConfig (Site L) ≃ SpinConfig (Site L) × SpinConfig (Site L))
    (he : ∀ z i, z i = 0 → (e z).1 i = false ∧ (e z).2 i = false)
    (u v : ExcConfig (Site L) → ℂ) (hu : ∑ z, ‖u z‖^2 = 1)
    (hv : ∀ z, ‖v z‖ = ‖u z‖ * Real.exp (-((excitationSites z).card * Real.log 3))) :
    ∑ x, (bitWeight x.1 * bitWeight x.2) * ‖v (e.symm x)‖^2 ≤ 1 := by
  rw [← e.sum_comp, ← hu]
  apply Finset.sum_le_sum
  intro z _
  rw [e.symm_apply_apply, hv]
  exact damped_term z _ (he z) _

end TFIMCKG.Gross
