module

public import TFIMCKG.NewResults.Charge.Count
public import TFIMCKG.OrderedBernoulliCoupling
import TFIMCKG.ScalarKMS

/-!
# Adding independent bonds to a parity graph

Appendix J.8.2, p. 135, L5298 and J.9.4, p. 141, L5402.
For fixed parity and support, sum over the coin configurations that
produce this support. Each open edge contributes a fair allocation
bit, including when the edge is already present in the parity graph.
-/

public section
namespace TFIMCKG
open scoped Classical

private theorem augment_edge (x : ℝ) (p u : Bool) :
    (if p then Real.tanh x else 1) *
        (∑ b : Bool, if p ⊔ b = u then bernoulliBitMass (Real.tanh x) b else 0) =
      (1 + Real.tanh x) * (if u then 1 - Real.exp (-2 * x) else Real.exp (-2 * x)) *
        (if u then 1 / 2 else if p then 0 else 1) := by
  cases p <;> cases u <;> simp [bernoulliBitMass, -neg_mul, -one_div] <;>
    linarith only [exp_neg_two_mul_one_add_tanh x]

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

/-- The joint mass of parity `P` and augmented graph `U`, before normalization. -/
theorem cycleMass_augment_fiber (P U : E → Bool) :
    cycleMass s d J P *
        (∑ ω : E → Bool, if P ⊔ ω = U then bernoulliProductMass (Real.tanh ∘ J) ω else 0) =
      (∏ e, (1 + Real.tanh (J e))) * fkBondWeight J U * allocationWeight s d U P := by
  have hf :
      (∑ ω : E → Bool, if P ⊔ ω = U then bernoulliProductMass (Real.tanh ∘ J) ω else 0) =
        ∏ e, ∑ b : Bool, if P e ⊔ b = U e then bernoulliBitMass (Real.tanh (J e)) b else 0 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have he : (∀ e, P e ⊔ ω e = U e) ↔ P ⊔ ω = U := funext_iff.symm
    simp only [Fintype.prod_ite_zero, he, bernoulliProductMass, Function.comp_apply]
  rw [cycleMass_eq, hf, allocationWeight]
  split
  · rw [fkBondWeight, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => augment_edge (J e) (P e) (U e)
  · rw [zero_mul, mul_zero]

/-- Keep both graphs in the test function. The factor outside the support
sum is independent of the two graphs, even when some couplings vanish. -/
theorem cycleMass_augment_joint (F : (E → Bool) → (E → Bool) → ℝ) :
    (∑ P, cycleMass s d J P *
      ∑ ω, bernoulliProductMass (Real.tanh ∘ J) ω * F P (P ⊔ ω)) =
    (∏ e, (1 + Real.tanh (J e))) *
      ∑ U, fkBondWeight J U * ∑ P, allocationWeight s d U P * F P U := by
  calc
    _ = ∑ U, ∑ P, (cycleMass s d J P *
        (∑ ω, if P ⊔ ω = U then bernoulliProductMass (Real.tanh ∘ J) ω else 0)) * F P U := by
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum]
      refine congrArg (cycleMass s d J P * ·) ?_
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      conv_rhs => rw [Finset.sum_comm]
      simp only [Fintype.sum_ite_eq]
    _ = _ := by
      simp only [cycleMass_augment_fiber, mul_assoc, ← Finset.mul_sum]

end TFIMCKG
