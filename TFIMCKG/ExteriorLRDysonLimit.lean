module
public import TFIMCKG.ExteriorLRPolynomialStep
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed

/-! At each fixed finite volume the deterministic Dyson remainder tends
to zero. The retained term is bounded by the volume-uniform scalar
site convolution constant, not by the finite total interaction. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology BigOperators

theorem exterior_lr_timeCoeff_rescale (n : ℕ) (t J : ℝ) :
    exteriorLRTimeCoeff n t*J^n=(2*t*J)^n/(n.factorial:ℝ) := by
  rw [mul_pow,mul_pow]
  unfold exteriorLRTimeCoeff
  ring

theorem exterior_lr_factorial_remainder_zero (t J : ℝ) :
    Tendsto (fun n : ℕ=>exteriorLRTimeCoeff n t*J^n) atTop (𝓝 0) := by
  simp_rw [exterior_lr_timeCoeff_rescale]
  exact (Real.summable_pow_div_factorial (2*t*J)).tendsto_atTop_zero

/-- A slightly less sharp but convenient Dyson profile, with exp in place of
(exp−1)/C. No global interaction norm occurs in the retained bound. -/
theorem exterior_lr_dyson_partial_limit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W F : ι→ι→ℝ) (X Y : Finset ι) (I C J t α z : ℝ) (hα : 0≤α)
    (hJ : 0≤J) (ht : 0≤t) (hI : 0≤I) (hC : 1≤C)
    (hW : ∀u v,0≤W u v) (hF : ∀u v,0≤F u v)
    (hdom : ∀u v,W u v≤I*F u v)
    (hconv : ∀u v,(∑ w,F u w*F w v)≤C*F u v)
    (hXY : Disjoint X Y)
    (h : ∀n,z≤α*exteriorLRDysonPartial W (fun v=>if v∈Y then 1 else 0) J X n t) :
    z≤α*(Real.exp (2*t*I*C)*(∑ u∈X,∑ v∈Y,F u v)) := by
  let f (v : ι) : ℝ := if v∈Y then 1 else 0
  let P := ∑ u∈X,∑ v∈Y,F u v
  let c := 2*t*I*C
  have hc : 0≤C := zero_le_one.trans hC
  have hP : 0≤P := Finset.sum_nonneg (fun u _=>Finset.sum_nonneg (fun v _=>hF u v))
  have hf (v : ι) : 0≤f v := by unfold f; split <;> norm_num
  have hB (n : ℕ) : (∑ u∈X,exteriorLRKernelIter W f n u)≤(I*C)^n*P := by
    cases n with
    | zero =>
      have hz : (∑ u∈X,f u)=0 := by
        apply Finset.sum_eq_zero
        intro u hu
        exact if_neg (Finset.disjoint_left.mp hXY hu)
      change (∑ u∈X,f u)≤(I*C)^0*P
      rw [hz,pow_zero,one_mul]
      exact hP
    | succ n =>
      have hCoeff : I^(n+1)*C^n≤(I*C)^(n+1) := by
        rw [mul_pow,pow_succ C n]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (pow_nonneg hc _) hC) (pow_nonneg hI _)
      have ht (u : ι) : (∑ v,F u v*f v)=∑ v∈Y,F u v := by
        have he (v : ι) : F u v*f v=if v∈Y then F u v else 0 := by
          unfold f
          split <;> simp
        simp_rw [he]
        rw [←Finset.sum_filter (s:=Finset.univ) (p:=fun v=>v∈Y)]
        simp
      calc
        _ ≤ ∑ u∈X,(I^(n+1)*C^n)*(∑ v,F u v*f v) := Finset.sum_le_sum
          (fun u _=>exterior_lr_kernel_iter_bound W F f I C hW hF hf hI hc hdom hconv n u)
        _ = (I^(n+1)*C^n)*P := by unfold P; simp_rw [ht]; rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff hP
  have hret (n : ℕ) :
      (∑ m∈Finset.range n,exteriorLRTimeCoeff m t*(∑ u∈X,exteriorLRKernelIter W f m u))≤
        Real.exp c*P := by
    calc
      _ ≤ ∑ m∈Finset.range n,exteriorLRTimeCoeff m t*((I*C)^m*P) :=
        Finset.sum_le_sum (fun m _=>mul_le_mul_of_nonneg_left (hB m) (exterior_lr_timeCoeff_nonneg m ht))
      _ = (∑ m∈Finset.range n,c^m/(m.factorial:ℝ))*P := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        rw [←mul_assoc,exterior_lr_timeCoeff_rescale,show 2*t*(I*C)=c by unfold c;ring]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hP
        rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
        exact (Real.summable_pow_div_factorial c).sum_le_tsum (Finset.range n)
          (fun m _=>by unfold c; positivity)
  have hstep (n : ℕ) : z≤α*(Real.exp c*P+exteriorLRTimeCoeff n t*J^n) :=
    (h n).trans (mul_le_mul_of_nonneg_left (add_le_add (hret n) le_rfl) hα)
  have hlim := ((tendsto_const_nhds (x:=Real.exp c*P)).add
    (exterior_lr_factorial_remainder_zero t J)).const_mul α
  simp only [add_zero] at hlim
  exact ge_of_tendsto' hlim hstep

end TFIMCKG
