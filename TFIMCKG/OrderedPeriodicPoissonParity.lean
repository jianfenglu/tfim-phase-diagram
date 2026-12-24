module
public import TFIMCKG.OrderedPoissonMoments
public import TFIMCKG.OrderedTrotterKernel

/-! Exact even/odd factors of a Poisson cell. The negative argument is
used only in the absolutely convergent q=-1 series, not in a formal
summation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The alternating Poisson moment at -1. -/
theorem orderedPoisson_alternatingMoment (r : ℝ≥0) :
    Integrable (fun k : ℕ => (-1:ℝ)^k) (poissonMeasure r) ∧
      ∫ k : ℕ, (-1:ℝ)^k ∂poissonMeasure r = Real.exp (-2*(r:ℝ)) := by
  have hs0 := NormedSpace.expSeries_div_hasSum_exp (-(r:ℝ))
  have hs1 := hs0.mul_left (Real.exp (-(r:ℝ)))
  have hs : HasSum (fun n : ℕ => (Real.exp (-(r:ℝ)) * (r:ℝ)^n / (n.factorial:ℝ)) * (-1:ℝ)^n)
      (Real.exp (-2*(r:ℝ))) := by
    rw [show Real.exp (-2*(r:ℝ)) = Real.exp (-(r:ℝ)) * NormedSpace.exp (-(r:ℝ)) by
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring]
    convert hs1 using 1
    funext n
    have hp : (-(r:ℝ))^n = (-1:ℝ)^n * (r:ℝ)^n := by rw [← mul_pow, neg_one_mul]
    rw [hp]
    ring
  have hi : Integrable (fun k : ℕ => (-1:ℝ)^k) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simp only [norm_pow,norm_neg,norm_one,one_pow,mul_one]
    simpa [one_pow,mul_one,norm_one] using
      (integrable_poissonMeasure_iff.mp (poissonMeasure_powMoment r 1 (by norm_num)).1)
  refine ⟨hi,?_⟩
  rw [integral_poissonMeasure' hi]
  simpa [smul_eq_mul] using hs.tsum_eq

/-- Raw one-cell parity probability, expressed in terms of the actual
transfer entry for the two adjacent observed spins. -/
def orderedPoissonParityValue (r : ℝ≥0) (a b : Bool) : ℝ :=
  ∫ k : ℕ, (if k % 2 = (if a=b then 0 else 1) then (1:ℝ) else 0) ∂poissonMeasure r

theorem orderedPoissonParityValue_transfer (r : ℝ≥0) (a b : Bool) :
    orderedPoissonParityValue r a b = Real.exp (-(r:ℝ))*transverseKernelFactor (r:ℝ) a b := by
  let S : ℝ := if a=b then 1 else -1
  have hpt (k : ℕ) :
      (if k % 2 = (if a=b then 0 else 1) then (1:ℝ) else 0) =
       ((1:ℝ)+S*(-1:ℝ)^k)/2 := by
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    have hk : (-1:ℝ)^k = (-1:ℝ)^(k % 2) := by
      conv_lhs => rw [← Nat.mod_add_div k 2]
      simp [pow_add,pow_mul]
    rcases hmod with h|h <;> by_cases hab : a=b <;> simp [h,hk,S,hab] <;> norm_num
  unfold orderedPoissonParityValue
  simp_rw [hpt,div_eq_mul_inv]
  rw [integral_mul_const,integral_add (integrable_const 1)
    ((orderedPoisson_alternatingMoment r).1.const_mul S),integral_const_mul,
    (orderedPoisson_alternatingMoment r).2]
  simp only [integral_const,measure_univ,ENNReal.toReal_one,one_smul]
  unfold transverseKernelFactor
  have hmul : Real.exp (-(r:ℝ)) * Real.exp (-(r:ℝ)) = Real.exp (-2*(r:ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hone : Real.exp (-(r:ℝ)) * Real.exp (r:ℝ) = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  by_cases hab : a=b
  · rw [if_pos hab,Real.cosh_eq,← mul_div_assoc,mul_add,hmul,hone]
    simp [S,hab,measureReal_def,div_eq_mul_inv]
  · rw [if_neg hab,Real.sinh_eq,← mul_div_assoc,mul_sub,hmul,hone]
    simp [S,hab,measureReal_def,div_eq_mul_inv,sub_eq_add_neg]

end TFIMCKG
