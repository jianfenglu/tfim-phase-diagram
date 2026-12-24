module

public import TFIMCKG.NewResults.Assembly.Positive

/-! Logarithmic radius for (L.13). The large-radius alternative uses the
whole-system bound (L.14). All powers and prefactors precede the box size. -/

public section

namespace TFIMCKG

private theorem choose_rod_radius {c C u : ℝ} (hc : 0 < c) (hC : 1 ≤ C)
    (hu : 1 ≤ u) (r₀ : ℕ) :
    ∃ r : ℕ, r₀ ≤ r ∧ C * u * Real.exp (-c * r) ≤ 1/8 ∧
      (r : ℝ) ≤ ((r₀ : ℝ) + 8*C/c + 1) + Real.log u / c := by
  let x := (r₀ : ℝ) + (8*C + Real.log u)/c
  have hC0 : 0 < C := by linarith
  have hu0 : 0 < u := by linarith
  have hl := Real.log_nonneg hu
  have hx : (r₀ : ℝ) ≤ x := le_add_of_nonneg_right (by positivity)
  let r := ⌈x⌉₊
  have hr : x ≤ (r : ℝ) := Nat.le_ceil x
  refine ⟨r, by exact_mod_cast hx.trans hr, ?_, ?_⟩
  · have hp : 8*C + Real.log u ≤ c * (r : ℝ) := by
      rw [mul_comm c]
      exact (div_le_iff₀ hc).mp ((le_add_of_nonneg_left (Nat.cast_nonneg r₀)).trans hr)
    have hb : 8*C*u ≤ Real.exp (c * r) := by
      apply le_trans _ (Real.exp_le_exp.mpr hp)
      rw [Real.exp_add, Real.exp_log hu0]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (8*C)]) hu0.le
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hb]
  · have h := Nat.ceil_lt_add_one ((Nat.cast_nonneg r₀).trans hx)
    apply h.le.trans
    unfold x
    rw [add_div]
    exact le_of_eq (by ring)

private theorem absorb_rod_radius {C c B u : ℝ} (hC : 1 ≤ C)
    (hu : 1 ≤ u) {r : ℕ} (hr : (r : ℝ) ≤ B + Real.log u / c) :
    C * u * Real.exp (C * (6 * r + 1)) ≤
      C * Real.exp (C * (6 * B + 1)) * u ^ (1 + 6*C/c) := by
  have hx : 0 < u := by linarith
  have h : 0 < C := by linarith
  calc
    _ ≤ C * u * Real.exp (C * (6 * (B + Real.log u / c) + 1)) := by gcongr
    _ = _ := by
      rw [show C * (6 * (B + Real.log u / c) + 1) =
        C * (6 * B + 1) + Real.log u * (6*C/c) by ring,
        Real.exp_add, ← Real.rpow_def_of_pos hx, Real.rpow_add hx, Real.rpow_one]
      ring

private theorem recover_rod_rate {M u p d s : ℝ}
    (hM : 0 < M) (hu : 0 < u) (hd : 0 ≤ d) (hs : 0 < s)
    (h : 1 ≤ 8 * (M * u^p * d^s)) :
    (8*M)⁻¹ ^ s⁻¹ * u⁻¹ ^ (p*s⁻¹) ≤ d := by
  have hh : (8*M)⁻¹ * (u^p)⁻¹ ≤ d^s := by
    rw [← mul_inv, inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith only [h]
  have hh' := Real.rpow_le_rpow (by positivity) hh (inv_pos.mpr hs).le
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.inv_rpow hu.le, ← Real.rpow_mul (by positivity),
    Real.rpow_rpow_inv hd hs.ne'] at hh'
  exact hh'

/-- Uniform conversion of the two radius alternatives in L.2.7, L5889.
The variable u is (N+2)/min(1,λ_rod) when the rod rate is positive. -/
theorem polynomial_of_rod_radius {c C s : ℝ} (hc : 0 < c) (hC : 1 ≤ C)
    (hs : 0 < s) (r₀ : ℕ) :
    ∃ a p : ℝ, 0 < a ∧ 0 < p ∧ ∀ (L : ℕ) (u d : ℝ), 1 ≤ u → 0 ≤ d →
      (∀ r : ℕ, r₀ ≤ r → 6*r < L →
        1 ≤ 4 * (C * u * Real.exp (-c * r) + C * u * Real.exp (C * r) * d^s)) →
      1 ≤ 4 * (Real.exp (C * ((L : ℝ)+1)) * d^s) → a * u⁻¹ ^ p ≤ d := by
  let B := (r₀ : ℝ) + 8*C/c + 1
  let M := C * Real.exp (C * (6 * B + 1))
  let p := 1 + 6*C/c
  have hC0 : 0 < C := by linarith
  have hM : 0 < M := by unfold M; positivity
  have hp : 0 < p := by unfold p; positivity
  refine ⟨(8*M)⁻¹ ^ s⁻¹, p*s⁻¹, by positivity, by positivity, ?_⟩
  intro L u d hu hd hloc hw
  have hu0 : 0 < u := by linarith
  obtain ⟨r, hr, he, hr'⟩ := choose_rod_radius hc hC hu r₀
  have ha : C*u*Real.exp (C*(6*r+1)) ≤ M * u^p := absorb_rod_radius hC hu hr'
  have hcost (x : ℝ) (hx : x ≤ 6*r+1) :
      C*u*Real.exp (C*x)*d^s ≤ M*u^p*d^s := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ ha) (Real.rpow_nonneg hd _)
    gcongr
  apply recover_rod_rate hM hu0 hd hs
  by_cases h : 6*r < L
  · linarith only [hloc r hr h, he, hcost r (by linarith [Nat.cast_nonneg (α := ℝ) r])]
  · have hL : (L : ℝ) ≤ 6*r := by exact_mod_cast le_of_not_gt h
    have h1 : 1 ≤ C*u := one_le_mul_of_one_le_of_one_le hC hu
    have h2 := hcost (L+1) (by linarith only [hL])
    have h3 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ Real.exp (C * ((L : ℝ)+1)) * d^s by positivity)
    linarith only [hw, h2, h3]

end TFIMCKG
