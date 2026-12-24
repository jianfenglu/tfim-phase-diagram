module

public import TFIMCKG.NewResults.Promotion.Lower
public import TFIMCKG.NewResults.AspectFree.Short
public import TFIMCKG.NewResults.Aspect.Thermal

/-!
# Winding in a free cylinder at one fixed aspect

Appendix J.3, pp. 122, 126, L4955–4957 and L5044. The physical limit
in (J.12) comes first for each geometry. A single sufficiently large
integer aspect then excludes every sequence of growing heights with
vanishing winding probability.
-/

public section
namespace TFIMCKG
open Filter Topology

theorem exists_winding_sequence {f : ℕ → ℝ} (hf : ∀ h, 1 ≤ h → 0 ≤ f h)
    (hbad : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ h : ℕ in atTop, δ ≤ f h) :
    ∃ H : ℕ → ℕ, Tendsto H atTop atTop ∧ Tendsto (fun i => f (H i)) atTop (𝓝 0) := by
  have he (i : ℕ) : ∃ h : ℕ, i+1 ≤ h ∧ f h < 1 / (i+1:ℝ) := by
    by_contra! h
    exact hbad ⟨_,by positivity,eventually_atTop.mpr ⟨i+1,h⟩⟩
  choose H hH hd using he
  refine ⟨H,tendsto_atTop_atTop.mpr fun i => ⟨i,fun a ha => by have := hH a; omega⟩,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (fun i => hf _ (by have := hH i; omega)) (fun i => (hd i).le)

/-- Every sufficiently large fixed integer aspect works. The lower
constant and the height threshold can depend on the chosen aspect. -/
theorem critical_eventually_free_winding_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∀ᶠ k : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ h : ℕ in atTop,
      δ ≤ 1 - Real.exp (-thermalSeamLoss K g 0 (h*k) h) := by
  intro K
  have hK : 0 < K := tfim_thermalCriticalCoupling_pos hg.le
  obtain ⟨c,C,hc,hC,hupper⟩ := critical_aspect_ratios_of_inputs hBG g hg
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hc)
  filter_upwards [critical_cover_lower_of_inputs hBG g hg (half_pos hc),
    he.eventually (eventually_gt_atTop (Real.log C)),eventually_ge_atTop 1] with k hl hr hk
  by_contra hbad
  obtain ⟨H,hH,hd⟩ := exists_winding_sequence
    (f := fun h => 1 - Real.exp (-thermalSeamLoss K g 0 (h*k) h))
    (fun _ hh => (thermal_free_winding_pos hK hg (Nat.mul_pos hh hk) hh).le) hbad
  obtain ⟨i,hi,hi'⟩ := ((hl H hH hd).and (hH.eventually (eventually_ge_atTop 5))).exists
  have hle := hi.2.trans (hupper k hk (H i) hi').2.2
  rw [← Real.exp_log hC,← Real.exp_add,Real.exp_le_exp] at hle
  change Real.log C < c/2 * k at hr
  linarith only [hr,hle]

theorem critical_fixed_free_winding_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ k : ℕ, 1 ≤ k ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ h : ℕ in atTop,
      (∀ᶠ M : ℕ in atTop, δ ≤ 1 - Real.exp (-seamLoss K g 0 M (h*k) h)) ∧
      δ ≤ 1 - Real.exp (-thermalSeamLoss K g 0 (h*k) h) := by
  intro K
  obtain ⟨k,hk,δ,hδ,hw⟩ := ((eventually_ge_atTop 1).and
    (critical_eventually_free_winding_of_inputs hBG g hg)).exists
  refine ⟨k,hk,δ/2,half_pos hδ,?_⟩
  filter_upwards [hw] with h hh
  have ht := (half_lt_self hδ).trans_le hh
  exact ⟨((seamLoss_tendsto K g 0 hg (h*k) h).neg.rexp.const_sub 1).eventually
    (le_mem_nhds ht),ht.le⟩

end TFIMCKG
