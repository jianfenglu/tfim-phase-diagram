module
public import TFIMCKG.FieldCutThreshold

/-! # A dyadic small-field sequence below the thermal threshold

At step n the trial coupling is K₀ + 3D Bₙ and the field is halved.
The upper envelope Bₙ shrinks by a factor 2/3. Adding 18 A Bₙ² to
the magnetization absorbs the quadratic errors exactly, since
1 + 18 (2/3)² = 18/2. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology

namespace Iteration

theorem positiveField_mono {K P g v w : ℝ}
    (hK : 0 ≤ K) (hP : K ≤ P) (hg : 0 ≤ g) (hv : 0 ≤ v) (hw : v ≤ w) :
    thermalInfinitePositiveField K g v ≤ thermalInfinitePositiveField P g w :=
  le_of_tendsto_of_tendsto' (thermalPositiveField_tendsto hK hg hv)
    (thermalPositiveField_tendsto (hK.trans hP) hg (hv.trans hw))
    (fun R => tfimLongitudinalFiniteMean_order (2*R+1) .free hK hP hg le_rfl hv hw
      (criticalBoxCenter R))

/-- The seed field is strictly positive even when the target coupling is zero. -/
theorem small_field {P g b : ℝ} (hP : 0 ≤ P) (hg : 0 ≤ g)
    (hsub : P < tfimThermalCriticalCoupling g) (hb : 0 < b) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ thermalInfinitePositiveField P g v < b := by
  have h : tfimThermalMagnetization P g ≤ 0 :=
    le_of_not_gt fun hpos =>
      hsub.not_ge (csInf_le (thermalOrdered_bddBelow g) ((thermalOrderedSet_iff hP hg).mpr hpos))
  obtain ⟨v,hv⟩ := exists_lt_of_ciInf_lt
    (f := fun w : Set.Ioi (0:ℝ) => thermalInfinitePositiveField P g w) (h.trans_lt hb)
  have ht : 0 < min v.val 1 := lt_min v.property zero_lt_one
  exact ⟨_, ht, min_le_right _ _,
    (positiveField_mono hP le_rfl hg ht.le (min_le_left _ _)).trans_lt hv⟩

private theorem envelope {K₀ P A D : ℝ} (hlt : K₀ < P) (hA : 0 < A) (hD : 0 < D) :
    ∃ b : ℝ, 0 < b ∧ A*b ≤ 1/6 ∧ K₀ + 3*D*b ≤ P := by
  let b := min ((1/6)/A) ((P-K₀)/(3*D))
  have hp := sub_pos.mpr hlt
  refine ⟨b, by unfold b; positivity, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hA).mp (min_le_left _ _)
  · have h : b*(3*D) ≤ P-K₀ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [h]

end Iteration

open Iteration in
/-- A linear upper estimate on a sequence of positive longitudinal fields
at every strictly subcritical coupling. -/
theorem subcritical_slope_of_inputs (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (hsub : K < tfimThermalCriticalCoupling g)
    (step : ∀ P : ℝ, 0 < P → ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
      ∀ k h B : ℝ, k ≤ P → 0 < h → h ≤ 1 → 0 < B → 0 < k - D * B →
      thermalInfinitePositiveField k g h < B →
      thermalInfinitePositiveField (k - D * B) g (h/2) ≤
        thermalInfinitePositiveField k g h / 2 + A * B^2) :
    ∃ C : ℝ, ∃ h : ℕ → ℝ, (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ n, thermalInfinitePositiveField K g (h n) ≤ C * h n := by
  obtain ⟨P,hKP,hP⟩ := exists_between hsub
  obtain ⟨K₀,hKK₀,hK₀P⟩ := exists_between hKP
  have hK₀ := hK.trans_lt hKK₀
  have hpos := hK.trans_lt hKP
  obtain ⟨A,D,hA,hD,hstep⟩ := step P hpos
  obtain ⟨b,hb,hAb,hDb⟩ := envelope hK₀P hA hD
  obtain ⟨v,hv,hv₁,hstart⟩ := small_field hpos.le hg.le hP hb
  let B (n : ℕ) := b*(2/3:ℝ)^n
  let k (n : ℕ) := K₀ + 3*D*B n
  let h (n : ℕ) := v*(1/2:ℝ)^n
  let m (n : ℕ) := thermalInfinitePositiveField (k n) g (h n)
  let C := (b + 18*A*b^2) / v
  have hB (n : ℕ) : 0 < B n := by unfold B; positivity
  have hBb (n : ℕ) : B n ≤ b :=
    mul_le_of_le_one_right hb.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hk (n : ℕ) : K₀ ≤ k n := le_add_of_nonneg_right (by have := hB n; positivity)
  have hkP (n : ℕ) : k n ≤ P :=
    (add_le_add_right (mul_le_mul_of_nonneg_left (hBb n) (by positivity : 0 ≤ 3*D)) K₀).trans hDb
  have hh (n : ℕ) : 0 < h n := by unfold h; positivity
  have hh₁ (n : ℕ) : h n ≤ 1 :=
    (mul_le_of_le_one_right hv.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hv₁
  have hBs (n : ℕ) : B (n+1) = B n * (2/3) := by unfold B; rw [pow_succ, mul_assoc]
  have hhs (n : ℕ) : h (n+1) = h n / 2 := by unfold h; rw [pow_succ]; ring
  have hks (n : ℕ) : k (n+1) = k n - D*B n := by unfold k; rw [hBs]; ring
  have hi (n : ℕ) : m n < B n ∧ m n + 18*A*(B n)^2 ≤ C * h n := by
    induction n with
    | zero =>
      have hm : m 0 < b := by
        have he : h 0 = v := by simp [h]
        unfold m
        rw [he]
        exact (positiveField_mono (hK₀.le.trans (hk 0)) (hkP 0) hg.le hv.le le_rfl).trans_lt hstart
      simp only [B, h, pow_zero, mul_one, C, div_mul_cancel₀ _ hv.ne']
      exact ⟨hm, add_le_add_left hm.le _⟩
    | succ n ih =>
      have hp : 0 < k n - D*B n := by rw [← hks]; exact hK₀.trans_le (hk _)
      have ht : m (n+1) ≤ m n / 2 + A*(B n)^2 := by
        unfold m
        rw [hks, hhs]
        exact hstep _ _ _ (hkP n) (hh n) (hh₁ n) (hB n) hp ih.1
      rw [hBs, hhs]
      have ha : A * B n ≤ 1/6 := (mul_le_mul_of_nonneg_left (hBb n) hA.le).trans hAb
      constructor
      · linarith only [ht, ih.1, mul_le_mul_of_nonneg_right ha (hB n).le]
      · linarith only [ht, ih.2]
  refine ⟨C,h,hh,?_,?_⟩
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul v
  · intro n
    refine (positiveField_mono hK (hKK₀.le.trans (hk n)) hg.le (hh n).le le_rfl).trans ?_
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 18*A*(B n)^2)).trans (hi n).2

end TFIMCKG
