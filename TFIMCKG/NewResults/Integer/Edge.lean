module

public import TFIMCKG.NewResults.Integer.Product
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The integer current on one edge

Appendix I.6.1, p. 115, L4744–4755 and Appendix J.9.1, p. 138,
L5363–5367. Projection onto even and odd counts gives the hyperbolic
cosine and sine. In the pooled series only the pair of literal zero
counts leaves the edge absent.
-/

public noncomputable section
namespace TFIMCKG

/-- Summing a fixed parity leaves the corresponding high-temperature factor. -/
theorem hasSum_count_parity (x : ℝ) (p : Bool) :
    HasSum (fun n : ℕ => if decide (Odd n) = p then x ^ n / n.factorial else 0)
      (Real.cosh x * (if p then Real.tanh x else 1)) := by
  have he (z : ℝ) : HasSum (fun n : ℕ => z ^ n / n.factorial) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  cases p
  · rw [ite_eq_right (by decide), mul_one, Real.cosh_eq]
    refine (((he x).add (he (-x))).div_const 2).congr_fun fun n => ?_
    by_cases hn : Odd n
    · simp [hn, hn.neg_pow, neg_div]
    · simp [hn, (Nat.not_odd_iff_even.mp hn).neg_pow, ← two_mul, mul_div_cancel_left₀]
  · rw [ite_eq_left rfl, Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (Real.cosh_pos _).ne', Real.sinh_eq]
    refine (((he x).sub (he (-x))).div_const 2).congr_fun fun n => ?_
    by_cases hn : Odd n
    · simp [hn, hn.neg_pow, neg_div, ← two_mul, mul_div_cancel_left₀]
    · simp [hn, (Nat.not_odd_iff_even.mp hn).neg_pow]

private theorem reserve_bit_mass (w : Bool → ℝ) (r : ℝ)
    (h : w false * w false * (1 - r) = 1) (p q u : Bool) :
    (∑ ω : Bool, if p ⊔ q ⊔ ω = u then
        w p * w q * (if ω then r else 1 - r) else 0) =
      if u then w p * w q - (if false = p ∧ false = q then 1 else 0)
      else (if false = p ∧ false = q then 1 else 0) := by
  have h' : w false * w false * r = w false * w false - 1 := by
    rw [← h]
    ring
  cases p <;> cases q <;> cases u <;> simp [h, h'] <;> ring

/-- The two count parities and the indicator of positive pooled count
have the same joint mass as two parity bits and an independent reserve.
The third output is the union of all three bits. -/
theorem hasSum_count_pair (x : ℝ) (t : Bool × Bool × Bool) :
    HasSum (fun n : ℕ × ℕ =>
      if (decide (Odd n.1), decide (Odd n.2), decide (0 < n.1 + n.2)) = t then
        x ^ n.1 / n.1.factorial * (x ^ n.2 / n.2.factorial) else 0)
      (∑ b : Bool × Bool × Bool,
        if (b.1, b.2.1, b.1 ⊔ b.2.1 ⊔ b.2.2) = t then
          (Real.cosh x * (if b.1 then Real.tanh x else 1)) *
          (Real.cosh x * (if b.2.1 then Real.tanh x else 1)) *
          (if b.2.2 then Real.tanh x ^ 2 else 1 - Real.tanh x ^ 2) else 0) := by
  let w (p : Bool) := Real.cosh x * (if p then Real.tanh x else 1)
  have hw : w false * w false * (1 - Real.tanh x ^ 2) = 1 := by
    have ht : Real.cosh x * Real.tanh x = Real.sinh x := by
      rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc, mul_div_cancel_left₀ _ (Real.cosh_pos _).ne']
    simp only [w, Bool.false_eq_true, ite_false, mul_one, ← sq]
    rw [mul_sub, mul_one, ← mul_pow, ht, Real.cosh_sq_sub_sinh_sq]
  rcases t with ⟨p, q, u⟩
  simp only [Fintype.sum_prod_type, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Fintype.sum_ite_eq']
  rw [reserve_bit_mass w _ hw]
  have h0 := hasSum_ite_eq ((0, 0) : ℕ × ℕ) (if false = p ∧ false = q then (1 : ℝ) else 0)
  have h := hasSum_real_pair (hasSum_count_parity x p) (hasSum_count_parity x q)
  cases u
  · refine h0.congr_fun ?_
    rintro ⟨m, n⟩
    by_cases hm : m + n = 0
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hm
      simp [ite_and]
    · simp [Nat.pos_of_ne_zero hm, ← Nat.add_eq_zero_iff, hm]
  · refine (h.sub h0).congr_fun ?_
    rintro ⟨m, n⟩
    rw [ite_zero_mul_ite_zero]
    by_cases hm : m + n = 0
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hm
      simp
    · simp [Nat.pos_of_ne_zero hm, ← Nat.add_eq_zero_iff, hm, ite_and]

end TFIMCKG
