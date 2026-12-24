module

public import TFIMCKG.NewResults.Transfer.Shift
import TFIMCKG.CriticalChebyshevFilter
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.Ring.Pow

/-! # A finite window of signed column moments

Appendix K.3.4, p. 150, L5631–5639. On a grid of step `k` inside the
window, the nonleading bases `x i ^ k` stay below a cutoff at distance
of order `1 / m` from one. A degree-`m` Chebyshev filter then separates
the unit Perron mass from all the other terms. This gives a uniform
finite-dimensional substitute for the weak-limit and Mellin argument.
-/

public section

namespace TFIMCKG

open Finset Polynomial

/-- For a cutoff at distance `δ / m`, the decay exponent grows as `√(m * δ)`. -/
private theorem exists_column_window_filter {δ A : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hA : 0 < A) :
    ∃ m : ℕ, 0 < m ∧ ∃ p : ℝ[X], p.natDegree ≤ m ∧ p.eval 1 = 1 ∧
      ∀ y ∈ Set.Icc (0 : ℝ) (1 - δ / m), |p.eval y| ≤ (1 / 2) / A := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((4 * A) ^ 2 / δ)
  have hm₀ : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hm' := Nat.cast_pos.mp hm₀
  have hκ : 0 ≤ δ / m := by positivity
  have hκ₁ : δ / m < 1 := (div_lt_one hm₀).mpr (hδ₁.trans_le (Nat.one_le_cast.mpr hm'))
  have hexp : 4 * A ≤ m * Real.sqrt (δ / m) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow (m : ℝ), Real.sq_sqrt hκ, sq (m : ℝ), mul_assoc, mul_div_cancel₀ _ hm₀.ne']
    exact ((div_lt_iff₀ hδ).mp hm).le
  obtain ⟨p, hd, hp⟩ := exists_polynomial_eval_criticalChebyshevFilter m (δ / m)
  refine ⟨m, hm', p, hd, (hp 1).trans (criticalChebyshevFilter_bounds m hκ hκ₁).1, ?_⟩
  intro y hy
  rw [hp]
  refine (criticalChebyshevFilter_sqrt_decay m hκ hκ₁ hy).trans ?_
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hA, div_mul_eq_mul_div,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [hexp, Real.add_one_le_exp (m * Real.sqrt (δ / m))]

/-- The grid fits inside the window and `2 * B * m` grid steps cover the height. -/
private theorem exists_column_window_step {B m h l : ℕ} (hB : 1 ≤ B) (hm : 0 < m)
    (hh : B * m ≤ h) (hl : h ≤ B * l) :
    ∃ k : ℕ, k * m ≤ l ∧ h ≤ k * (2 * B * m) := by
  have hml := Nat.le_of_mul_le_mul_left (hh.trans hl) hB
  have hk := Nat.div_pos hml hm
  refine ⟨l / m, Nat.div_mul_le_self _ _, ?_⟩
  calc
    h ≤ B * l := hl
    _ ≤ B * (m * (l / m) + m) := Nat.mul_le_mul_left B (Nat.lt_mul_div_self_add hm).le
    _ ≤ B * (m * (l / m) + m * (l / m)) :=
      Nat.mul_le_mul_left B (Nat.add_le_add_left (Nat.le_mul_of_pos_right m hk) _)
    _ = _ := by ring

/-- Bernoulli's inequality transfers the height-scale gap to the grid. -/
private theorem column_window_pow_le {B m h k : ℕ} {x q : ℝ}
    (hB : 1 ≤ B) (hm : 0 < m) (hk : h ≤ k * (2 * B * m))
    (hx : 0 ≤ x ∧ x ≤ 1) (hq : x ^ h ≤ q) :
    x ^ k ≤ 1 - (1 - q) / (2 * B) / m := by
  have hb := one_add_mul_sub_le_pow ((neg_nonpos.mpr zero_le_one).trans
    (pow_nonneg hx.1 k)) (2 * B * m)
  rw [← pow_mul] at hb
  have ht := hb.trans ((pow_le_pow_of_le_one hx.1 hx.2 hk).trans hq)
  push_cast at ht
  rw [le_sub_comm, div_div, div_le_iff₀ (by positivity)]
  linarith only [ht]

/-- The polynomial test is a linear combination of the moments on the grid. -/
private theorem column_window_eval {ι : Type*} [Fintype ι] (p : ℝ[X]) (x v : ι → ℝ)
    (n k : ℕ) :
    (∑ j ∈ range (p.natDegree + 1), p.coeff j * columnTransform x v (n + k * j)) =
      p.eval 1 + ∑ i, v i * x i ^ n * p.eval (x i ^ k) := by
  simp only [columnTransform, eval_eq_sum_range, one_pow, mul_add, mul_one, mul_sum,
    sum_add_distrib]
  rw [sum_comm]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  rw [pow_add, pow_mul]
  ring

/-- The positive transform bounds the total error from the nonleading terms. -/
private theorem column_window_tail_le {ι : Type*} [Fintype ι] {x u v : ι → ℝ}
    {p : ℝ[X]} {n k : ℕ} {A : ℝ} (hA : 0 < A) (hx : ∀ i, 0 ≤ x i)
    (hv : ∀ i, |v i| ≤ u i) (ha : columnTransform x u n ≤ A)
    (hp : ∀ i, |p.eval (x i ^ k)| ≤ (1 / 2) / A) :
    |∑ i, v i * x i ^ n * p.eval (x i ^ k)| ≤ 1 / 2 := by
  have hu (i : ι) := (abs_nonneg _).trans (hv i)
  calc
    _ ≤ ∑ i, |v i * x i ^ n * p.eval (x i ^ k)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, u i * x i ^ n * ((1 / 2) / A) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (hx i) n)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hv i) (pow_nonneg (hx i) n))
        (hp i) (abs_nonneg _) (mul_nonneg (hu i) (pow_nonneg (hx i) n))
    _ ≤ A * ((1 / 2) / A) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans ha)
        (by positivity)
    _ = _ := mul_div_cancel₀ _ hA.ne'

/-- For sufficiently large `h` with `h ≤ B * l`, at least one signed moment
in `[n, n + l]` has absolute value bounded away from zero. The constants
depend only on the height-scale gap, the positive mass bound and the aspect
parameter, uniformly in the starting point and size of the spectrum. -/
theorem exists_le_abs_columnTransform_in_window (q A : ℝ)
    (hq₀ : 0 ≤ q) (hq : q < 1) (hA : 1 ≤ A) (B : ℕ) (hB : 1 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ H : ℕ, ∀ h l n : ℕ, H ≤ h → h ≤ B * l →
      ∀ (ι : Type) [Fintype ι] (x u v : ι → ℝ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      (∀ i, x i ^ h ≤ q) → (∀ i, |v i| ≤ u i) → columnTransform x u n ≤ A →
      ∃ j : ℕ, j ≤ l ∧ ε ≤ |columnTransform x v (n + j)| := by
  have hA₀ := zero_lt_one.trans_le hA
  have hB₁ : (1 : ℝ) ≤ B := Nat.one_le_cast.mpr hB
  have hδ : 0 < (1 - q) / (2 * B) := div_pos (sub_pos.mpr hq) (by positivity)
  have hδ₁ : (1 - q) / (2 * B) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith only [hq₀, hB₁]
  obtain ⟨m, hm, p, hd, hp₁, hp⟩ := exists_column_window_filter hδ hδ₁ hA₀
  let S := ∑ j ∈ range (p.natDegree + 1), |p.coeff j|
  have hS : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  let ε := (1 / 2) / (S + 1)
  have hε : 0 < ε := by
    unfold ε
    positivity
  have hsmall : S * ε < 1 / 2 :=
    (mul_lt_mul_of_pos_right (lt_add_of_pos_right S zero_lt_one) hε).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  refine ⟨ε, hε, B * m, ?_⟩
  intro h l n hh hl ι _ x u v hx hgap hv ha
  obtain ⟨k, hkl, hk⟩ := exists_column_window_step hB hm hh hl
  have htail := column_window_tail_le (p := p) (k := k) hA₀ (fun i => (hx i).1) hv ha
    (fun i => hp _ ⟨pow_nonneg (hx i).1 k, column_window_pow_le hB hm hk (hx i) (hgap i)⟩)
  by_contra! hall
  have hbound : |∑ j ∈ range (p.natDegree + 1),
      p.coeff j * columnTransform x v (n + k * j)| ≤ S * ε := by
    unfold S
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have hjm := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hd
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hall _ ((Nat.mul_le_mul_left k hjm).trans hkl)).le
      (abs_nonneg _)
  rw [column_window_eval, hp₁] at hbound
  linarith only [(abs_le.mp hbound).2, (abs_le.mp htail).1, hsmall]

end TFIMCKG
