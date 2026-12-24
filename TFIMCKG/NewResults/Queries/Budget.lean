module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local exponential moment bounds for the finite query recursion of Appendix L.2.5
(pp. 159–160, L5842–5851). The excess over one halves at each complete ball radius.
The same weight bounds both the total moment and twice the failure contribution. -/

@[expose] public noncomputable section
namespace TFIMCKG

/-- Weight at distance `r` from the outer ring for radius `t` and size bound `d`. -/
def queryWeight (d t r : ℕ) : ℝ :=
  1 + 1 / (8 * (d : ℝ)) * (1 / 2 : ℝ) ^ (r / t)

/-- Exponential cost per queried external address. -/
def queryRate (d : ℕ) : ℝ :=
  (1 / (8 * (d : ℝ))) / (16 * (d : ℝ))

theorem one_le_queryWeight (d t r : ℕ) : 1 ≤ queryWeight d t r := by
  unfold queryWeight
  exact le_add_of_nonneg_right (by positivity)

variable {d t r l : ℕ}

theorem queryRate_pos (hd : 1 ≤ d) : 0 < queryRate d := by
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  unfold queryRate
  positivity

/-- For a fixed radius the excess over one is uniformly small beyond a finite width. -/
theorem exists_queryWeight_le_exp (hd : 1 ≤ d) (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℕ, 0 < w ∧ ∀ r ≥ w, queryWeight d t r ≤ Real.exp ε := by
  let κ := 1 / (8 * (d : ℝ))
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / κ)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k * t + 1, Nat.succ_pos _, ?_⟩
  intro r hr
  have hkr : k ≤ r / t := (Nat.le_div_iff_mul_le ht).mpr (Nat.le_of_succ_le hr)
  have hp := (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num) hkr).trans hk.le
  change 1 + κ * (1 / 2 : ℝ) ^ (r / t) ≤ Real.exp ε
  rw [mul_comm κ, add_comm]
  exact (add_le_add_left ((le_div_iff₀ hκ).mp hp) 1).trans (Real.add_one_le_exp ε)

private theorem half_pow_dist {s : ℕ} (ht : 1 ≤ t) (h : r ≤ s + t) :
    (1 / 2 : ℝ) ^ (s / t) ≤ 2 * (1 / 2 : ℝ) ^ (r / t) := by
  have hdiv := Nat.div_le_div_right (c := t) h
  rw [Nat.add_div_right s ht] at hdiv
  have hp := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) hdiv
  rw [pow_succ] at hp
  linarith only [hp]

private theorem query_exp_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  refine (Real.exp_bound_div_one_sub_of_interval hx (by linarith only [hx'])).trans ?_
  rw [div_le_iff₀ (by linarith only [hx'])]
  linarith only [mul_le_mul_of_nonneg_right hx' hx]

private theorem query_budget_scalar {D p x δ W : ℝ} (hD : 1 ≤ D)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / (8 * D)) (hx : 0 ≤ x) (hx' : x ≤ p / 8)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / (16 * D)) (hW : W ≤ Real.exp (D * (2 * p))) :
    Real.exp x * (1 - δ + δ * W) ≤ 1 + p ∧ Real.exp x * δ * W ≤ (1 + p) / 2 := by
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hDp := (le_div_iff₀ (by positivity : 0 < 8 * D)).mp hp'
  have hDδ := (le_div_iff₀ (by positivity : 0 < 16 * D)).mp hδ'
  have hp₁ : p ≤ 1 := by linarith only [hDp, mul_le_mul_of_nonneg_right hD hp]
  have hδ₁ : δ ≤ 1 / 16 := by linarith only [hDδ, mul_le_mul_of_nonneg_right hD hδ]
  have hE := query_exp_le hx (by linarith only [hx', hp₁])
  have hE₂ : Real.exp x ≤ 2 := by linarith only [hE, hx', hp₁]
  have hW' := hW.trans (query_exp_le (by positivity) (by linarith only [hDp]))
  have hδW : δ * W ≤ δ + p / 4 := by
    linarith only [mul_le_mul_of_nonneg_left hW' hδ, mul_le_mul_of_nonneg_right hDδ hp]
  have hEW := mul_le_mul_of_nonneg_left hδW (Real.exp_pos x).le
  have hEp := mul_le_mul_of_nonneg_right hE₂ hp
  constructor
  · linarith only [hEW, hEp, hE, hx', hp]
  · linarith only [hEW, hEp, mul_le_mul_of_nonneg_right hE₂ hδ, hδ₁]

/-- The ball contains at most `d` external addresses and has at most `d` children.
A child can decrease the distance by at most one radius. The external addresses
contribute only when the ball reaches the ring. -/
theorem query_budget {ι : Type*} {δ : ℝ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / (16 * (d : ℝ))) (F : Finset ι) (g : ι → ℕ)
    (hF : F.card ≤ d) (hg : ∀ j ∈ F, r ≤ g j + t) (hl : l ≤ d) (hr : 0 < l → r ≤ t) :
    Real.exp (queryRate d * l) *
        (1 - δ + δ * ∏ j ∈ F, queryWeight d t (g j)) ≤ queryWeight d t r ∧
      Real.exp (queryRate d * l) * δ * (∏ j ∈ F, queryWeight d t (g j)) ≤
        queryWeight d t r / 2 := by
  let κ := 1 / (8 * (d : ℝ))
  let p := κ * (1 / 2 : ℝ) ^ (r / t)
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd₀ : 0 < (d : ℝ) := zero_lt_one.trans_le hd₁
  have hκ : 0 < κ := by unfold κ; positivity
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ κ := mul_le_of_le_one_right hκ.le
    (pow_le_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))
  have hshift (s : ℕ) (hs : r ≤ s + t) :
      κ * (1 / 2 : ℝ) ^ (s / t) ≤ 2 * p := by
    unfold p
    rw [mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (half_pow_dist ht hs) hκ.le
  have hcost : queryRate d * l ≤ p / 8 := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h, Nat.cast_zero, mul_zero]
      positivity
    · have hnear := hshift 0 (by rw [Nat.zero_add]; exact hr h)
      rw [Nat.zero_div, pow_zero, mul_one] at hnear
      calc
        _ ≤ queryRate d * d :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (queryRate_pos hd).le
        _ = κ / 16 := by
          change κ / (16 * (d : ℝ)) * d = κ / 16
          rw [← div_div, div_mul_cancel₀ _ hd₀.ne']
        _ ≤ p / 8 := by linarith only [hnear]
  refine query_budget_scalar hd₁ hp hp'
    (mul_nonneg (queryRate_pos hd).le (Nat.cast_nonneg l)) hcost hδ hδ' ?_
  calc
    _ ≤ ∏ _j ∈ F, Real.exp (2 * p) := by
      refine Finset.prod_le_prod₀ (fun j _ => zero_le_one.trans (one_le_queryWeight _ _ _)) ?_
      intro j hj
      change 1 + κ * (1 / 2 : ℝ) ^ (g j / t) ≤ Real.exp (2 * p)
      rw [add_comm]
      exact (add_le_add_left (hshift (g j) (hg j hj)) 1).trans (Real.add_one_le_exp _)
    _ = Real.exp (F.card * (2 * p)) := by rw [Finset.prod_const, Real.exp_nat_mul]
    _ ≤ Real.exp (d * (2 * p)) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (by positivity))

end TFIMCKG
