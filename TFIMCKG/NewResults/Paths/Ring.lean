module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar ring estimates of Appendix L.2.6 (p. 160, L5853–5865).
The law of the number of queried addresses may change at every step.
The two-term estimate propagates the additive error without taking its powers. -/

@[expose] public section
namespace TFIMCKG
open Real

/-- The two finite averages in L5859–5862 use the same law on query counts.
Here `v` and `v'` are the variations on the inner and outer rings. -/
def ringVariationStep (C a δ : ℝ) (r : ℕ) (v v' D : ℝ) : Prop :=
  ∃ (P : ℕ → ℝ) (T : Finset ℕ), (∀ n ∈ T, 0 ≤ P n) ∧
    (∑ n ∈ T, P n) = 1 ∧ (∑ n ∈ T, P n * exp (a * n)) ≤ exp (δ * r) ∧
    v ≤ (∑ n ∈ T, P n * min v' (exp (C * n))) + D

variable {C a δ v v' D : ℝ} {r : ℕ}

/-- Group an arbitrary finite sampling law by its query count. We sum over the
image of `f`, so no bound on the number of addresses is needed here. -/
theorem ringVariationStep_of_finset {ι : Type*} (S : Finset ι) (p : ι → ℝ) (f : ι → ℕ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (h1 : (∑ i ∈ S, p i) = 1)
    (hm : (∑ i ∈ S, p i * exp (a * f i)) ≤ exp (δ * r))
    (hv : v ≤ (∑ i ∈ S, p i * min v' (exp (C * f i))) + D) :
    ringVariationStep C a δ r v v' D := by
  let P (n : ℕ) := ∑ i ∈ S with f i = n, p i
  have hsum (F : ℕ → ℝ) :
      (∑ n ∈ S.image f, P n * F n) = ∑ i ∈ S, p i * F (f i) := by
    apply Finset.sum_image' (fun i => p i * F (f i))
    intro i _
    unfold P
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  refine ⟨P, S.image f, fun n _ => ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i hi => hp i (Finset.mem_filter.mp hi).1
  · exact (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem f) p).trans h1
  · rwa [hsum (fun n => exp (a * n))]
  · rwa [hsum (fun n => min v' (exp (C * n)))]

private theorem min_le_exp_add {u t E θ : ℝ} (hv : v' ≤ exp u + E) (hE : 0 ≤ E)
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    min v' (exp t) ≤ exp (θ * t + (1 - θ) * u) + E := by
  calc
    _ ≤ min (exp u + E) (exp t + E) := min_le_min hv (le_add_of_nonneg_right hE)
    _ = exp (min u t) + E := by rw [min_add_add_right, exp_monotone.map_min]
    _ ≤ _ := by
      apply add_le_add_left
      apply exp_le_exp_of_le
      calc
        min u t = θ * min u t + (1 - θ) * min u t := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hθ₁))

/-- One inward step replaces the exponent `b` by `(1 - θ) * b + δ` and
adds `D` to the accumulated error `E`, as in L5865. -/
theorem ringVariationStep.le {b E θ : ℝ} (h : ringVariationStep C a δ r v v' D)
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hθC : θ * C ≤ a)
    (hE : 0 ≤ E) (hv : v' ≤ exp (b * r) + E) :
    v ≤ exp (((1 - θ) * b + δ) * r) + (E + D) := by
  obtain ⟨P, T, hp, h1, hm, hstep⟩ := h
  let A := exp ((1 - θ) * (b * r))
  have hpoint (n : ℕ) : min v' (exp (C * n)) ≤ exp (a * n) * A + E := by
    refine (min_le_exp_add hv hE hθ hθ₁).trans ?_
    unfold A
    rw [← exp_add, ← mul_assoc θ]
    exact add_le_add_left (exp_le_exp_of_le (add_le_add_left
      (mul_le_mul_of_nonneg_right hθC (Nat.cast_nonneg n)) _)) _
  calc
    v ≤ (∑ n ∈ T, P n * min v' (exp (C * n))) + D := hstep
    _ ≤ (∑ n ∈ T, P n * (exp (a * n) * A + E)) + D :=
      add_le_add_left (Finset.sum_le_sum fun n hn =>
        mul_le_mul_of_nonneg_left (hpoint n) (hp n hn)) _
    _ = (∑ n ∈ T, P n * exp (a * n)) * A + E + D := by
      simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
    _ ≤ exp (δ * r) * A + E + D :=
      add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right hm (exp_pos _).le) _) _
    _ = _ := by
      unfold A
      rw [← exp_add, add_mul, mul_assoc, add_comm (δ * r), add_assoc]

/-- Iterating the two-term bound along any chain of `k` successive rings.
The affine update of the exponent has fixed point `B` when `δ = θ * B`. -/
theorem ring_variation_rounds {θ B b : ℝ} {w : ℕ} {V : ℕ → ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hθC : θ * C ≤ a) (hD : 0 ≤ D)
    (hcrude : ∀ j, r ≤ j → j ≤ 2 * r → V j ≤ exp (b * r))
    (hstep : ∀ j, r ≤ j → j + w ≤ 2 * r →
      ringVariationStep C a (θ * B) r (V j) (V (j + w)) D)
    (k j : ℕ) (hj : r ≤ j) (hfit : j + k * w ≤ 2 * r) :
    V j ≤ exp (((1 - θ) ^ k * (b - B) + B) * r) + k * D := by
  induction k generalizing j with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero] at hfit
    rw [pow_zero, one_mul, sub_add_cancel, Nat.cast_zero, zero_mul, add_zero]
    exact hcrude j hj hfit
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm] at hfit
    have hnext := ih (j + w) (hj.trans (Nat.le_add_right j w)) hfit
    have hs := hstep j hj ((Nat.le_add_right _ _).trans hfit)
    have he : (1 - θ) ^ k.succ * (b - B) + B =
        (1 - θ) * ((1 - θ) ^ k * (b - B) + B) + θ * B := by
      rw [pow_succ]
      ring
    rw [he, Nat.cast_succ, add_mul _ 1 D, one_mul]
    exact hs.le hθ hθ₁ hθC (mul_nonneg (Nat.cast_nonneg k) hD) hnext

/-- Uniform constants for the scalar estimate in (L.10). Choose the ring
spacing `w` so that the moment exponent is at most `δ`. The only subsequent
restriction on the radius is `k * w ≤ r`. -/
theorem ring_variation_iteration {η : ℝ} (hC : 0 < C) (ha : 0 < a) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ k : ℕ, ∀ w r : ℕ, k * w ≤ r →
      ∀ (V : ℕ → ℝ) (D : ℝ), 0 ≤ D →
        (∀ j, r ≤ j → j ≤ 2 * r → V j ≤ exp (16 * C * r)) →
        (∀ j, r ≤ j → j + w ≤ 2 * r →
          ringVariationStep C a δ r (V j) (V (j + w)) D) →
        V r ≤ exp (η * r) + k * D := by
  let θ := min (1 / 2 : ℝ) (a / (2 * C))
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ₁ : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hθC : θ * C ≤ a := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp
      (show θ ≤ a / (2 * C) from min_le_right _ _)
    linarith only [h, ha]
  have h16 : 0 < 16 * C := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < η / 2 / (16 * C)) (sub_lt_self 1 hθ)
  have hsmall : (1 - θ) ^ k * (16 * C - η / 4) + η / 4 ≤ η := by
    have hle := mul_le_mul_of_nonneg_left
      (sub_le_self (16 * C) (by positivity : 0 ≤ η / 4))
      (pow_nonneg (sub_nonneg.mpr hθ₁) k)
    linarith only [hle, (lt_div_iff₀ h16).mp hk, hη]
  refine ⟨θ * (η / 4), by positivity, k, ?_⟩
  intro w r hfit V D hD hcrude hstep
  have hfit' : r + k * w ≤ 2 * r := by
    rw [two_mul]
    exact Nat.add_le_add_left hfit _
  refine (ring_variation_rounds hθ.le hθ₁ hθC hD hcrude hstep k r le_rfl hfit').trans ?_
  exact add_le_add_left (exp_le_exp_of_le
    (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg r))) _

end TFIMCKG
