module

public import TFIMCKG.NewResults.Charge.Cycle

/-!
# The even reserve on a pair of parity graphs

Appendix I.6.1, p. 115, L4744–4755. For each edge, first sum all
reserve marks that produce the same support bit. The resulting two
weights agree with those obtained by taking the pooled parity, adding
an even mark, and allocating the occupied edges to one replica.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {E : Type} [Fintype E]

/-- Group product weights by the support they induce. -/
private theorem sum_support_fibers (A : E → Bool → ℝ) (f : E → Bool → Bool)
    (F : (E → Bool) → ℝ) :
    (∑ ω : E → Bool, (∏ e, A e (ω e)) * F (fun e => f e (ω e))) =
      ∑ U : E → Bool, (∏ e, ∑ b, if f e b = U e then A e b else 0) * F U := by
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have he (U : E → Bool) :
      (∀ e, f e (ω e) = U e) ↔ (fun e => f e (ω e)) = U := funext_iff.symm
  simp only [Fintype.prod_ite_zero, he, ite_mul, zero_mul, Fintype.sum_ite_eq]

private theorem reserve_edge (x : ℝ) (p q u : Bool) :
    (∑ b : Bool, if p ⊔ (p ^^ q) ⊔ b = u then
      Real.cosh x ^ 2 * ((if p then Real.tanh x else 1) *
        (if p ^^ q then Real.tanh x else 1)) *
        (if b then Real.tanh x ^ 2 else 1 - Real.tanh x ^ 2) else 0) =
    ∑ b : Bool, if q ⊔ b = u then
      (if q then Real.tanh (2 * x) else 1) *
        ((if b then Real.cosh (2 * x) - 1 else 1) *
          (if q ⊔ b then 1 / 2 else if p then 0 else 1)) else 0 := by
  have ht (y : ℝ) : Real.cosh y * Real.tanh y = Real.sinh y := by
    rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc, mul_div_cancel_left₀ _ (Real.cosh_pos _).ne']
  have hs : Real.cosh x ^ 2 * Real.tanh x ^ 2 = Real.sinh x ^ 2 := by rw [← mul_pow, ht]
  have hd : Real.cosh (2 * x) - 1 = 2 * Real.sinh x ^ 2 := by
    rw [Real.cosh_two_mul]
    linarith only [Real.cosh_sq_sub_sinh_sq x]
  have ho := ht (2 * x)
  rw [Real.sinh_two_mul] at ho
  cases p <;> cases q <;> cases u <;> simp
  · linear_combination Real.cosh_sq_sub_sinh_sq x - hs
  · linear_combination hs - hd / 2
  · linear_combination Real.cosh x * ht x - ho / 2
  · linear_combination hs - hd / 2
  · linear_combination Real.cosh x * ht x - ho / 2

/-- With the first parity fixed at `P` and total parity `Q`, the other
parity is their XOR. This identity keeps every observable of the support. -/
theorem sum_reserveWeight_pair (J : E → ℝ) (P Q : E → Bool) (F : (E → Bool) → ℝ) :
    (∏ e, Real.cosh (J e)) ^ 2 *
      ((∏ e, if P e then Real.tanh (J e) else 1) *
        (∏ e, if exteriorSpinXor P Q e then Real.tanh (J e) else 1)) *
      (∑ ω, reserveWeight J ω * F (P ⊔ exteriorSpinXor P Q ⊔ ω)) =
    parityWeight J Q * ∑ ω : E → Bool,
      (∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1) *
        ((∏ e, if (Q ⊔ ω) e then 1 / 2 else if P e then 0 else 1) * F (Q ⊔ ω)) := by
  let A (e : E) (b : Bool) := Real.cosh (J e) ^ 2 *
    ((if P e then Real.tanh (J e) else 1) * (if P e ^^ Q e then Real.tanh (J e) else 1)) *
    (if b then Real.tanh (J e) ^ 2 else 1 - Real.tanh (J e) ^ 2)
  let B (e : E) (b : Bool) := (if Q e then Real.tanh (2 * J e) else 1) *
    ((if b then Real.cosh (2 * J e) - 1 else 1) *
      (if Q e ⊔ b then 1 / 2 else if P e then 0 else 1))
  let f (e : E) (b : Bool) := P e ⊔ (P e ^^ Q e) ⊔ b
  let g (e : E) (b : Bool) := Q e ⊔ b
  have h : (∑ ω : E → Bool, (∏ e, A e (ω e)) * F (fun e => f e (ω e))) =
      ∑ ω : E → Bool, (∏ e, B e (ω e)) * F (fun e => g e (ω e)) := by
    rw [sum_support_fibers, sum_support_fibers]
    refine Finset.sum_congr rfl fun U _ => congrArg (· * F U) ?_
    exact Finset.prod_congr rfl fun e _ => reserve_edge (J e) (P e) (Q e) (U e)
  simp only [A, B, f, g, Finset.prod_mul_distrib, Finset.prod_pow, mul_assoc,
    ← Finset.mul_sum] at h
  simp only [mul_assoc]
  exact h

end TFIMCKG
