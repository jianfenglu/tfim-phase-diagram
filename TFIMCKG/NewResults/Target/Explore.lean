module

public import TFIMCKG.NewResults.Flags.Packed
import TFIMCKG.NewResults.Flags.Moments
import TFIMCKG.NewResults.Blocks.Condition

/-!
# Flags on rods unseen by the opposite exploration

Appendix J.7.5, pp. 133–134, L5264–5273. The set of tested rods
inside a target projection can depend arbitrarily on the flags outside.
Exchange the target flags with an independent copy before testing them.
-/

public section
namespace TFIMCKG
open Finset
open scoped Classical

variable {R : Type} [Fintype R] {p : ℝ}

private theorem flagMass_resample (p : ℝ) (s : Finset R) (F : (R → Bool) → Prop) :
    flagMass p F = ∑ φ, bernoulliProductMass (fun _ => p) φ *
      flagMass p (fun ψ => F (s.piecewise ψ φ)) := by
  let μ := bernoulliProductMass (fun _ : R => p)
  have he (φ ψ : R → Bool) :
      μ (s.piecewise ψ φ) * μ (s.piecewise φ ψ) = μ φ * μ ψ := by
    unfold μ bernoulliProductMass
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [hi, mul_comm]
  calc
    _ = ∑ φ, ∑ ψ, if F φ then μ φ * μ ψ else 0 := by
      simp only [sum_ite_irrel, sum_const_zero, ← mul_sum, μ, bernoulliProduct_totalMass, mul_one]
      rfl
    _ = ∑ φ, ∑ ψ, if F (s.piecewise ψ φ) then
          μ (s.piecewise ψ φ) * μ (s.piecewise φ ψ) else 0 :=
      (sum_blockExchange s (fun φ ψ => if F φ then μ φ * μ ψ else 0)).symm
    _ = _ := by
      simp only [he, flagMass, orderedMeasuredEventMass, mul_sum, mul_ite_zero]
      rfl

/-- If a set of rods inside B is determined by the flags outside B,
then reaching at least m of them with all their flags closed has
probability at most (1−p)^m. No division by a fiber mass is needed. -/
theorem flagMass_unseen (hp : p ∈ Set.Icc (0:ℝ) 1) (B : Set R)
    (T : (R → Bool) → Finset R) (hT : ∀ φ, ∀ x ∈ T φ, x ∈ B)
    (hc : ∀ φ ψ, (∀ x, x ∉ B → φ x = ψ x) → T φ = T ψ) (m : ℕ) :
    flagMass p (fun φ => m ≤ (T φ).card ∧ ∀ x ∈ T φ, φ x = false) ≤ (1-p)^m := by
  let s := univ.filter (· ∈ B)
  let μ := bernoulliProductMass (fun _ : R => p)
  rw [flagMass_resample p s]
  refine le_trans (b := ∑ φ, μ φ * (1-p)^m) (sum_le_sum fun φ _ => ?_) ?_
  · refine mul_le_mul_of_nonneg_left ?_ (bernoulliProductMass_nonneg _ (fun _ => hp) φ)
    have ht (ψ : R → Bool) : T (s.piecewise ψ φ) = T φ :=
      hc _ _ fun x hx => piecewise_eq_of_notMem s ψ φ (by simp [s, hx])
    by_cases hm : m ≤ (T φ).card
    · refine (flagMass_mono hp (G := orderedFKAllValue (T φ) false) ?_).trans ?_
      · intro ψ h x hx
        have hψ := h.2 x (by rwa [ht])
        rwa [piecewise_eq_of_mem s ψ φ (mem_filter.mpr ⟨mem_univ _, hT φ x hx⟩)] at hψ
      rw [flagMass, bernoulliProductMass_allValue, prod_const]
      exact pow_le_pow_of_le_one (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1) hm
    simp only [flagMass, orderedMeasuredEventMass, ht, hm, false_and, ite_false, sum_const_zero]
    exact pow_nonneg (sub_nonneg.mpr hp.2) _
  · rw [← sum_mul, show ∑ φ, μ φ = 1 from bernoulliProduct_totalMass _, one_mul]

end TFIMCKG
