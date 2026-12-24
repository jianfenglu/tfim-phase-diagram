module

public import TFIMCKG.NewResults.Plateau.Critical

/-!
# Critical ratios at integer aspect

Appendix J.2.2, p. 119, L4883–4885. Use the square trace estimate for
the transverse twist and the pressure bound for the double cover. The
same two constants work on fine meshes and in the physical limit.
-/

public section
namespace TFIMCKG
open Filter

/-- The two estimates (J.4) at width `h*k`, including the fine-mesh form. -/
theorem critical_aspect_ratios_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ h : ℕ, 5 ≤ h →
      (∀ᶠ M : ℕ in atTop,
        c * Real.exp (-C * k) ≤ Real.exp (-seamLoss K g K M (h*k) h) ∧
        Real.exp (-coverLoss K g M (h*k) h) ≤ C * Real.exp (-c * k)) ∧
      c * Real.exp (-C * k) ≤ Real.exp (-thermalSeamLoss K g K (h*k) h) ∧
      Real.exp (-thermalCoverLoss K g (h*k) h) ≤ C * Real.exp (-c * k) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨A,hA,hs⟩ := critical_square_estimates hBG g hg
  obtain ⟨b,B,hb,hB,hr⟩ := critical_mesh_suppression_of_inputs hBG g hg
  let c := min (Real.exp (-(9*A))) b
  let C := max (9*A) B
  have hc : 0 < c := lt_min (Real.exp_pos _) hb
  have hC : 0 < C := hB.trans_le (le_max_right _ _)
  refine ⟨c,C,hc,hC,fun k hk h hh => ?_⟩
  have hn := Nat.le_mul_of_pos_right h hk
  have hdiv : ((h*k:ℕ):ℝ) / h = k := by
    rw [Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity : (h:ℝ) ≠ 0)]
  have hm : ∀ᶠ M : ℕ in atTop,
      c * Real.exp (-C * k) ≤ Real.exp (-seamLoss K g K M (h*k) h) ∧
      Real.exp (-coverLoss K g M (h*k) h) ≤ C * Real.exp (-c * k) := by
    filter_upwards [hs h,hr h (by omega)] with M hS hR
    have hx := seamLoss_periodic_long hK hg hA.le (by omega : 3 ≤ h) hn
      (hS _ (by omega : 3 ≤ (h+1)/2) (by omega)).1 (hS h (by omega) le_rfl).2
    have hy := (hR _ hn).2
    rw [hdiv] at hx hy
    constructor
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      have hmul := mul_le_mul_of_nonneg_right (show 9*A ≤ C from le_max_left _ _)
        (Nat.cast_nonneg k : (0:ℝ) ≤ k)
      linarith only [hx,hmul]
    · refine hy.trans (mul_le_mul (le_max_right _ _) ?_ (Real.exp_pos _).le hC.le)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
        (Nat.cast_nonneg k))
  exact ⟨hm,ge_of_tendsto (seamLoss_tendsto K g K hg (h*k) h).neg.rexp
      (hm.mono fun _ hM => hM.1),
    le_of_tendsto (coverLoss_tendsto K g hg (h*k) h).neg.rexp
      (hm.mono fun _ hM => hM.2)⟩

end TFIMCKG
