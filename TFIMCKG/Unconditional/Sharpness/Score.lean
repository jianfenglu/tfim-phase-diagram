module

public import TFIMCKG.Unconditional.Sharpness.Cluster
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Exact edge-by-edge derivative of a finite normalized FK expectation.
The derivative of the log weight has a constant term, which disappears
when differentiating the quotient.
-/
@[expose] public noncomputable section

namespace TFIMCKG.Sharpness
open scoped Classical
open Finset

namespace Law
variable {E : Type} [Fintype E] [DecidableEq E]

theorem quotient_deriv (μ : Law E) (f g : (E → Bool) → ℝ)
    (W : ℝ → (E → Bool) → ℝ) (x : ℝ)
    (hW : W x = μ.w) (hd : ∀ a, HasDerivAt (fun t => W t a) (μ.w a * g a) x) :
    HasDerivAt (fun t => (∑ a, W t a * f a) / (∑ a, W t a)) (μ.cov f g) x := by
  have hA := HasDerivAt.fun_sum (u := univ) (fun a _ => (hd a).mul_const (f a))
  have hB := HasDerivAt.fun_sum (u := univ) (fun a _ => hd a)
  have ht : 0 < ∑ a, W x a := by rw [hW]; exact μ.total_pos
  convert hA.fun_div hB ht.ne' using 1
  change μ.cov f g =
    ((∑ a, μ.w a * g a * f a) * (∑ a, W x a) -
      (∑ a, W x a * f a) * (∑ a, μ.w a * g a)) / (∑ a, W x a)^2
  simp only [cov,avg,hW,mul_assoc,mul_comm (g _) (f _)]
  change _ = (_ * μ.total - _ ) / μ.total ^ 2
  field_simp [μ.total_pos.ne']

theorem cov_linear (μ : Law E) (f : (E → Bool) → ℝ) (c k : E → ℝ) :
    μ.cov f (fun a => ∑ i, (c i * bit i a - k i)) = ∑ i, c i * μ.cov f (bit i) := by
  have ha (a : E → Bool) :
      f a * ∑ i, (c i * bit i a - k i) =
        ∑ i, (c i * (f a * bit i a) - k i * f a) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [cov]
  simp only [ha,avg_sum,avg_sub,avg_mul,avg_const]
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold cov
  ring

end Law

/-- Coefficient of a single open-bond indicator in the derivative. -/
def rate (v j : ℝ) : ℝ := 2 * v / (1 - Real.exp (-2*j))

private theorem one_bond {q : ℝ → ℝ} {v x : ℝ} (hq : HasDerivAt q v x)
    (hp : 0 < q x) (b : Bool) :
    let p := fun t => Real.exp (-2*q t)
    HasDerivAt (fun t => if b then 1 - p t else p t)
      ((if b then 1 - p x else p x) * (rate v (q x) * (if b then 1 else 0) - 2*v)) x := by
  intro p
  have h : HasDerivAt p (Real.exp (-2*q x) * (-2*v)) x := (hq.const_mul (-2)).exp
  have hn : 0 < 1 - Real.exp (-2 * q x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  cases b
  · simp only [Bool.false_eq_true,ite_false,mul_zero,zero_sub]
    convert h using 1
    dsimp [p]
    ring
  · simp only [ite_true,mul_one]
    convert h.const_sub 1 using 1
    dsimp [rate,p]
    rw [mul_sub,mul_div_cancel₀ _ hn.ne']
    ring

variable {V E : Type} [Fintype V] [Fintype E]
variable (s d : E → V) (J : ℝ → E → ℝ) (v : E → ℝ) (x : ℝ)
variable (hJ : ∀ i, 0 < J x i) (hd : ∀ i, HasDerivAt (fun t => J t i) (v i) x)

include hJ hd in
theorem weight_deriv (a : E → Bool) :
    HasDerivAt (fun t => fkBondWeight (J t) a)
      (fkBondWeight (J x) a * ∑ i, (rate (v i) (J x i) * Law.bit i a - 2*v i)) x := by
  let W (i : E) (t : ℝ) := if a i then 1 - Real.exp (-2*J t i) else Real.exp (-2*J t i)
  let D (i : E) := rate (v i) (J x i) * Law.bit i a - 2*v i
  have h (i : E) : HasDerivAt (W i) (W i x * D i) x := one_bond (hd i) (hJ i) (a i)
  convert HasDerivAt.fun_finsetProd (u := univ) (fun i _ => h i) using 1
  · rfl
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [smul_eq_mul,← mul_assoc,prod_erase_mul _ _ hi]
  rfl

include hJ hd in
theorem marginal_deriv (a : E → Bool) :
    HasDerivAt (fun t => fkFreeBondMarginal s d (J t) a)
      (fkFreeBondMarginal s d (J x) a *
        ∑ i, (rate (v i) (J x i) * Law.bit i a - 2*v i)) x := by
  unfold fkFreeBondMarginal
  simp_rw [fkFreeBondWeight_eq_two_pow_clusters,mul_assoc]
  exact (weight_deriv J v x hJ hd a).const_mul _

include hJ hd in
theorem average_deriv (f : (E → Bool) → ℝ) :
    HasDerivAt (fun t => fkFreeAverage s d (J t) f)
      (∑ i, rate (v i) (J x i) * (bonds s d (J x) hJ).cov f (Law.bit i)) x := by
  rw [← Law.cov_linear _ _ _ (fun i => 2*v i)]
  exact Law.quotient_deriv _ _ _ (fun t => fkFreeBondMarginal s d (J t)) x rfl
    (marginal_deriv s d J v x hJ hd)

end TFIMCKG.Sharpness
