module

public import TFIMCKG.OrderedFiniteContourCost
import Mathlib.Algebra.Ring.GeomSum

/-!
# Real moments from geometric tails

Appendix J.2.2, p. 120, L4889–4897. Sum the finite tail expansion of
`u ^ ⌊m/2⌋` with `u = exp(D/2)`. The factor `u-1` from the expansion
cancels the geometric denominator, uniformly as `D` decreases to zero.
-/

public section
namespace TFIMCKG
open Filter Finset

variable {X : Type} [Fintype X] {μ : X → ℝ}

private theorem half_pow_tail_sum (u : ℝ) {m N : ℕ} (hm : m/2 ≤ N) :
    u^(m/2) = 1 + (u-1) * ∑ j ∈ range N, if 2*(j+1) ≤ m then u^j else 0 := by
  have hf : (range N).filter (fun j => 2*(j+1) ≤ m) = range (m/2) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, hf, mul_geom_sum]
  ring

private theorem sum_half_pow_eq_tail (hs : ∑ x, μ x = 1) (m : X → ℕ) (u : ℝ) :
    (∑ x, μ x * u^(m x/2)) =
      1 + (u-1) * ∑ j ∈ range (univ.sup m), u^j *
        orderedMeasuredEventMass μ (fun x => 2*(j+1) ≤ m x) := by
  have hm (x) : m x/2 ≤ univ.sup m :=
    (Nat.div_le_self _ _).trans (le_sup (mem_univ x))
  simp_rw [fun x => half_pow_tail_sum u (hm x), mul_add, mul_one]
  rw [sum_add_distrib, hs]
  congr 1
  simp only [orderedMeasuredEventMass, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

private theorem exp_mul_one_sub_le {D : ℝ} (hD₁ : D ≤ 1) :
    Real.exp (D/2) * (1-D) ≤ 1-D/2 := by
  have hp : 0 ≤ 1-D/2 := by linarith only [hD₁]
  have he : Real.exp (D/2) * (1-D/2) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (D/2))
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ ≤ Real.exp (D/2) * (1-D/2)^2 :=
      mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg D]) (Real.exp_pos _).le
    _ = Real.exp (D/2) * (1-D/2) * (1-D/2) := by rw [sq, mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_right he hp).trans_eq (one_mul _)

private theorem sum_half_pow_le_of_geometric (hs : ∑ x, μ x = 1) (m : X → ℕ)
    {D : ℝ} (hD : 0 ≤ D) (hD₁ : D ≤ 1)
    (ht : ∀ j : ℕ, orderedMeasuredEventMass μ (fun x => 2*j ≤ m x) ≤ 2*(1-D)^j) :
    ∑ x, μ x * Real.exp (D/2)^(m x/2) ≤ 3 := by
  let u := Real.exp (D/2)
  let q := u*(1-D)
  have hu : 1 ≤ u := Real.one_le_exp (by positivity)
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hq : 0 ≤ q := mul_nonneg hu₀ (sub_nonneg.mpr hD₁)
  have hq' : (u-1)*(1-D) ≤ 1-q := by
    have h : q ≤ 1-D/2 := exp_mul_one_sub_le hD₁
    unfold q at h ⊢
    linarith only [h]
  have hj (j : ℕ) : (u-1) * (u^j *
      orderedMeasuredEventMass μ (fun x => 2*(j+1) ≤ m x)) ≤ 2 * ((1-q) * q^j) := by
    calc
      _ ≤ (u-1) * (u^j * (2*(1-D)^(j+1))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (ht _) (pow_nonneg hu₀ _)) (sub_nonneg.mpr hu)
      _ = 2 * (((u-1)*(1-D)) * q^j) := by
        unfold q
        rw [pow_succ, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hq' (pow_nonneg hq _)) (by norm_num)
  rw [sum_half_pow_eq_tail hs m, mul_sum]
  have he := sum_le_sum (s := range (univ.sup m)) fun j _ => hj j
  rw [← mul_sum (range _) _ 2, ← mul_sum _ _ (1-q), mul_neg_geom_sum] at he
  change 1 + ∑ j ∈ range (univ.sup m), (u-1) * (u^j *
    orderedMeasuredEventMass μ (fun x => 2*(j+1) ≤ m x)) ≤ 3
  linarith only [he,pow_nonneg hq (univ.sup m)]

/-- A normalized exponential moment at rate `D/4`, uniform in the
geometric parameter and the underlying finite space. -/
theorem sum_exp_le_of_geometric (hμ : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (m : X → ℕ) {D : ℝ} (hD : 0 ≤ D) (hD₁ : D ≤ 1)
    (ht : ∀ j : ℕ, orderedMeasuredEventMass μ (fun x => 2*j ≤ m x) ≤ 2*(1-D)^j) :
    ∑ x, μ x * Real.exp (D * m x / 4) ≤ 6 := by
  have he : Real.exp (1/2) ≤ 2 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq ?_
    norm_num
  have hx (x) : Real.exp (D * m x / 4) ≤ 2 * Real.exp (D/2)^(m x/2) := by
    have hm : (m x : ℝ) ≤ 2 * ((m x/2 : ℕ):ℝ) + 2 := by
      exact_mod_cast (show m x ≤ 2*(m x/2)+2 by omega)
    calc
      _ ≤ Real.exp (1/2 + ((m x/2 : ℕ):ℝ) * (D/2)) := by
        rw [Real.exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_left hm hD, hD₁]
      _ ≤ _ := by
        rw [Real.exp_add, Real.exp_nat_mul]
        exact mul_le_mul_of_nonneg_right he (by positivity)
  calc
    _ ≤ 2 * ∑ x, μ x * Real.exp (D/2)^(m x/2) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left (hx x) (hμ x)
    _ ≤ 6 := by linarith only [sum_half_pow_le_of_geometric hs m hD hD₁ ht]

private theorem rpow_le_mul_exp {D F r y : ℝ} (hF : 0 ≤ F) (hr : 0 < r) (hy : 0 ≤ y)
    (h : 4*r ≤ F*D) : y ^ r ≤ F ^ r * Real.exp (D*y/4) := by
  have hbase : y ≤ F * Real.exp (D*y/4/r) := by
    calc
      _ ≤ F * (D*y/4/r) := by
        rw [← mul_div_assoc, le_div_iff₀ hr]
        linarith only [mul_le_mul_of_nonneg_right h hy]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith only [Real.add_one_le_exp (D*y/4/r)]) hF
  refine (Real.rpow_le_rpow hy hbase hr.le).trans_eq ?_
  rw [Real.mul_rpow hF (Real.exp_pos _).le, ← Real.exp_mul, div_mul_cancel₀ _ hr.ne']

/-- The real moment estimate of (J.7). The exponential growth rate
can depend on the fixed moment order. -/
theorem exists_aspect_moment {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (r : ℝ) (hr : 1 ≤ r) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
      ∀ {X : Type} [Fintype X] (μ : X → ℝ) (m : X → ℕ) (D : ℝ),
        (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 →
        (∀ j : ℕ, orderedMeasuredEventMass μ (fun x => 2*j ≤ m x) ≤ 2*(1-D)^j) →
        D ≤ 1 → c * Real.exp (-C*k) ≤ D →
        (∑ x, μ x * Real.rpow (m x) r) ≤ Real.exp (A*k) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hlim : Tendsto (fun k : ℕ => c * Real.exp k) atTop atTop :=
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  refine ⟨(C+1)*(r+1),by positivity,?_⟩
  filter_upwards [hlim.eventually (eventually_ge_atTop (max 6 (4*r)))] with k hk
  intro X _ μ m D hμ hs ht hD₁ hD
  let F := Real.exp ((C+1)*k)
  have hF : 0 ≤ F := (Real.exp_pos _).le
  have hD₀ : 0 ≤ D := (mul_nonneg hc.le (Real.exp_pos _).le).trans hD
  have hFD : max 6 (4*r) ≤ F*D := by
    refine hk.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hD hF))
    unfold F
    rw [mul_left_comm, ← Real.exp_add, show (C+1)*(k:ℝ) + -C*k = k by ring]
  have h6 : 6 ≤ F := (le_max_left _ _).trans (hFD.trans (mul_le_of_le_one_right hF hD₁))
  have h4 : 4*r ≤ F*D := (le_max_right _ _).trans hFD
  calc
    _ ≤ F ^ r * ∑ x, μ x * Real.exp (D * m x / 4) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm (F ^ r)]
      exact mul_le_mul_of_nonneg_left (rpow_le_mul_exp hF hr₀ (Nat.cast_nonneg _) h4) (hμ x)
    _ ≤ F ^ r * F := mul_le_mul_of_nonneg_left
      ((sum_exp_le_of_geometric hμ hs m hD₀ hD₁ ht).trans h6) (Real.rpow_nonneg hF _)
    _ = _ := by
      unfold F
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring

end TFIMCKG
