module

public import TFIMCKG.NewResults.Aspect.Bounds

/-!
# A common window from the two aspect estimates

Appendix J.2.2, p. 120, L4894–4897. Apply the finite tail bounds with
`a = c/8` and `B = C+1`. Both probabilities together cost at most
`3 exp(-2ak)`, so one exponential error covers the entire interval.
-/

public section
namespace TFIMCKG
open Filter

/-- The probability estimate of (J.7) for any finite law satisfying the
two estimates (J.5)–(J.6) and the aspect bounds (J.4). The threshold in
`k` depends only on `c` and `C`. -/
theorem exists_aspect_window {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ᶠ k : ℕ in atTop,
      ∀ {X : Type} [Fintype X] (μ : X → ℝ) (m : X → ℕ) (D R : ℝ),
        (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 →
        (∑ x, μ x * (1/2 : ℝ) ^ m x)^2 ≤ R →
        (∀ j : ℕ, orderedMeasuredEventMass μ (fun x => 2*j ≤ m x) ≤ 2*(1-D)^j) →
        D ≤ 1 → c * Real.exp (-C * k) ≤ D → R ≤ C * Real.exp (-c * k) →
        orderedMeasuredEventMass μ (fun x => (m x : ℝ) < a*k) ≤ Real.exp (-a*k) ∧
        orderedMeasuredEventMass μ (fun x => Real.exp (B*k) < (m x : ℝ)) ≤ Real.exp (-a*k) ∧
        1 - Real.exp (-a*k) ≤ orderedMeasuredEventMass μ
          (fun x => a*k ≤ (m x : ℝ) ∧ (m x : ℝ) ≤ Real.exp (B*k)) := by
  let a := c/8
  let B := C+1
  have ha : 0 < a := by unfold a; positivity
  have hB : 0 < B := by unfold B; positivity
  have large (r : ℝ) (hr : 0 < r) (b : ℝ) : ∀ᶠ k : ℕ in atTop, b ≤ Real.exp (r*k) :=
    (Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hr)).eventually
        (eventually_ge_atTop b)
  refine ⟨a,B,ha,hB,?_⟩
  filter_upwards [large a ha 3, large (2*a) (by positivity) C, large B hB 4]
    with k hk hkC hkB
  intro X _ μ m D R hμ hsum hm hgeom hD₁ hD hR
  have hl : orderedMeasuredEventMass μ (fun x => (m x : ℝ) < a*k) ≤
      Real.exp (-2*a*k) := by
    have hs : (∑ x, μ x * (1/2 : ℝ) ^ m x) ≤ Real.exp (-3*a*k) := by
      refine le_of_sq_le_sq ((hm.trans hR).trans ?_) (Real.exp_pos _).le
      refine (mul_le_mul_of_nonneg_right hkC (Real.exp_pos _).le).trans_eq ?_
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold a
      ring
    refine (orderedMeasuredEventMass_lt_le_exp_mul_half_pow hμ m (a*k)).trans
      ((mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  have hu : orderedMeasuredEventMass μ (fun x => Real.exp (B*k) < (m x : ℝ)) ≤
      2 * Real.exp (-2*a*k) := by
    have hD₀ : 0 ≤ D := (mul_nonneg hc.le (Real.exp_pos _).le).trans hD
    have hrate : 2*a*k ≤ Real.exp (B*k)/4 * D := by
      calc
        2*a*k = c/4 * k := by unfold a; ring
        _ ≤ c/4 * Real.exp k := mul_le_mul_of_nonneg_left
          (by linarith only [Real.add_one_le_exp k]) (by positivity)
        _ = c/4 * Real.exp (B*k + -C*k) := by
          rw [show B*(k:ℝ) + -C*k = k by unfold B; ring]
        _ = Real.exp (B*k)/4 * (c * Real.exp (-C*k)) := by rw [Real.exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
    refine (orderedMeasuredEventMass_gt_le_exp_of_geometric hμ m hD₀ hD₁ hkB hgeom).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hrate])) (by norm_num)
  have he : 3 * Real.exp (-2*a*k) ≤ Real.exp (-a*k) := by
    refine (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hp := Real.exp_pos (-2*a*k)
  refine ⟨hl.trans (by linarith only [he,hp]),hu.trans (by linarith only [he,hp]),?_⟩
  exact le_trans (by linarith only [hl,hu,he])
    (orderedMeasuredEventMass_interval_ge hμ hsum m (a*k) (Real.exp (B*k)))

end TFIMCKG
