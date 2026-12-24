module

public import TFIMCKG.OrderedPoissonMoments
public import Mathlib.Data.Nat.Choose.Multinomial

/-! Exact splitting of finite Poisson masses. This is the numerical
identity needed to verify the standard conditional iid marked-point
construction against independently counted subintervals. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

variable {I : Type*} [Fintype I]

/-- Independent Poisson counts with rates r⋅pᵢ have joint mass equal to
the Poisson total-count mass times the exact multinomial allocation
mass. This is pointwise, including zero rates and zero counts. -/
theorem poissonProductMass_split (r : ℝ≥0) (p : I → ℝ≥0) (hp : ∑ i, p i = 1) (k : I → ℕ) :
    (∏ i, (poissonMeasure (r*p i)).real {k i}) =
      (poissonMeasure r).real {∑ i, k i} *
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, (p i : ℝ)^(k i)) := by
  classical
  simp_rw [ProbabilityTheory.poissonMeasure_real_singleton,NNReal.coe_mul,mul_pow]
  have hex : ∏ i, Real.exp (-((r:ℝ)*(p i:ℝ))) = Real.exp (-(r:ℝ)) := by
    rw [← Real.exp_sum]
    have hs : ∑ i, (p i:ℝ) = 1 := by exact_mod_cast hp
    congr 1
    simp only [← neg_mul,← Finset.mul_sum,hs,mul_one]
  have hfac : (∏ i, ((k i).factorial:ℝ)) *
      (Nat.multinomial Finset.univ k : ℝ) = ((∑ i, k i).factorial : ℝ) := by
    exact_mod_cast Nat.multinomial_spec (Finset.univ : Finset I) k
  have hpos : (∏ i, ((k i).factorial:ℝ)) ≠ 0 := by positivity
  calc
    _ = Real.exp (-(r:ℝ)) * (r:ℝ)^(∑ i, k i) *
        (∏ i, (p i:ℝ)^(k i)) / ∏ i, ((k i).factorial:ℝ) := by
      rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_mul_distrib,hex,Finset.prod_pow_eq_pow_sum]
      ring
    _ = _ := by
      rw [← hfac]
      have hm : (Nat.multinomial Finset.univ k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.multinomial_pos Finset.univ k).ne'
      field_simp [hpos,hm]

end TFIMCKG
