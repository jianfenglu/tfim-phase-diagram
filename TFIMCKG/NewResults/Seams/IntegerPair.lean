module

public import TFIMCKG.NewResults.Integer.Law

/-!
# Two neutral integer currents with deletions in the second graph

Appendix J.5, p. 129, L5157–5159. Here `D` is the set of deleted bonds.
We retain both parity graphs and report pooled support only off `D`.
Setting the support bit on `D` to true on both sides lets the reserve
there sum out independently of the test.
-/

public noncomputable section
namespace TFIMCKG
open scoped Classical

private theorem hasSum_count_pair_hidden (x y : ℝ) (t : Bool × Bool × Bool) :
    HasSum (fun n : ℕ × ℕ =>
      if (decide (Odd n.1), decide (Odd n.2), true) = t then
        x ^ n.1 / n.1.factorial * (y ^ n.2 / n.2.factorial) else 0)
      (∑ b : Bool × Bool × Bool,
        if (b.1, b.2.1, true) = t then
          (Real.cosh x * (if b.1 then Real.tanh x else 1)) *
          (Real.cosh y * (if b.2.1 then Real.tanh y else 1)) *
          (if b.2.2 then Real.tanh x ^ 2 else 1 - Real.tanh x ^ 2) else 0) := by
  rcases t with ⟨p, q, u⟩
  cases u
  · simp [hasSum_zero]
  · simp only [Fintype.sum_prod_type, Prod.mk.injEq, and_true, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, ← mul_add, add_sub_cancel, mul_one]
    simpa only [ite_zero_mul_ite_zero, ite_and] using
      hasSum_real_pair (hasSum_count_parity x p) (hasSum_count_parity y q)

variable {V E : Type} [Fintype E]

private theorem sum_arrow_prod {A B : Type} [Fintype A] [Fintype B] (f : (E → A × B) → ℝ) :
    ∑ u, f u = ∑ a : E → A, ∑ b : E → B, f (fun e => (a e, b e)) := by
  rw [← (Equiv.arrowProdEquivProdArrow E (fun _ => A) (fun _ => B)).symm.sum_comp]
  exact Fintype.sum_prod_type _

/-- The second current has zero coupling on `D`. Testing its parity together
with the first parity and the pooled interior support gives the cycle law
with the original independent reserve. -/
theorem hasSum_neutralCurrentMass_pair_deleted (s d : E → V) (J : E → ℝ)
    (D : Set E) [DecidablePred (fun e => e ∈ D)]
    (F : (E → Bool) → (E → Bool) → (E → Bool) → ℝ) :
    HasSum (fun N : (E → ℕ) × (E → ℕ) =>
      neutralCurrentMass s d J N.1 *
        neutralCurrentMass s d (fun e => if e ∈ D then 0 else J e) N.2 *
        F (integerParity N.1) (integerParity N.2)
          (fun e => decide (e ∈ D) || integerSupport (N.1 + N.2) e))
      ((∏ e, Real.cosh (J e)) * (∏ e, Real.cosh (if e ∈ D then 0 else J e)) *
        ∑ P, ∑ R, cycleMass s d J P * cycleMass s d (fun e => if e ∈ D then 0 else J e) R *
          ∑ ω, reserveWeight J ω * F P R (fun e => decide (e ∈ D) || (P ⊔ R ⊔ ω) e)) := by
  let J' := fun e => if e ∈ D then 0 else J e
  have hs := hasSum_product_fibers
    (fun e (n : ℕ × ℕ) => J e ^ n.1 / n.1.factorial * (J' e ^ n.2 / n.2.factorial))
    (fun e (b : Bool × Bool × Bool) =>
      (Real.cosh (J e) * (if b.1 then Real.tanh (J e) else 1)) *
      (Real.cosh (J' e) * (if b.2.1 then Real.tanh (J' e) else 1)) *
      (if b.2.2 then Real.tanh (J e) ^ 2 else 1 - Real.tanh (J e) ^ 2))
    (fun e n => (decide (Odd n.1), decide (Odd n.2), decide (e ∈ D) || decide (0 < n.1 + n.2)))
    (fun e b => (b.1, b.2.1, decide (e ∈ D) || (b.1 ⊔ b.2.1 ⊔ b.2.2)))
    (fun e t => by
      by_cases he : e ∈ D
      · simpa only [decide_eq_true he, Bool.true_or] using
          hasSum_count_pair_hidden (J e) (J' e) t
      · simpa only [J', ite_eq_right he, decide_eq_false he, Bool.false_or] using
          hasSum_count_pair (J e) t)
    (fun t =>
      let P := fun e => (t e).1
      let R := fun e => (t e).2.1
      if binaryIncidence s d (binaryBit ∘ P) = 0 ∧ binaryIncidence s d (binaryBit ∘ R) = 0
      then F P R (fun e => (t e).2.2) else 0)
  have h := (Equiv.arrowProdEquivProdArrow E (fun _ => ℕ) (fun _ => ℕ)).symm.hasSum_iff.mpr hs
  have regroup (a b c d u v : ℝ) : a * b * (c * d) * u * v = a * c * (b * d * (u * v)) := by
    rw [mul_mul_mul_comm a b c d, mul_assoc, mul_assoc]
  simp only [sum_arrow_prod, Finset.prod_mul_distrib, regroup] at h
  simp only [neutralCurrentMass, cycleMass_eq, Finset.mul_sum, ite_zero_mul_ite_zero]
  simp only [ite_zero_mul, mul_ite_zero] at h ⊢
  exact h

end TFIMCKG
