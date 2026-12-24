module

public import TFIMCKG.NewResults.Anchor.Span

/-!
# Numerical choices for the square-torus argument

Appendix J.8.2–4, L5298–5307 and L5320–5339. The scale and the
number of trials are chosen before the list of geometric tests. Its
size and widths then determine the rod budget and the fixed aspect.
-/

public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical Topology

theorem critical_square_anchor_scale_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ (d : ℝ) (A : ℕ), 0 < d ∧ 5 ≤ A ∧ ∀ L : ℕ, A ≤ L → ∀ᶠ M in atTop,
      let s := graphFKSrc (M := M) (cylinderSrc (w := L) (h := L))
      let t := graphFKDst (M := M) (cylinderDst (w := L) (h := L))
      let J := graphFKCoupling (V := CylinderVertex L L) M (cylinderCoupling (w := L) (h := L) K K K) g
      d^2 ≤ augmentedParityMass s t J (fun _ U =>
        FlatBoth s t (transverseSwap L L M) (horizontalSwap L L M) U) ∧
      Real.exp (-seamDeletionInteraction K g M L (L/A)) < d^2/2 := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨C,_,hc⟩ := critical_square_estimates hBG g hg
  let d := Real.exp (-C)
  have hd : 0 < d := Real.exp_pos _
  obtain ⟨A,hA,ha⟩ := critical_seam_switch_cost_of_inputs hBG g hg (show 0 < d^2/2 by positivity)
  refine ⟨d,A,hd,hA,fun L hL => ?_⟩
  have hc' : 1 ≤ L/A := Nat.div_pos hL (by omega)
  filter_upwards [hc L,ha _ hc'] with M hm he
  intro s t J
  refine ⟨?_,he L (Nat.mul_div_le L A)⟩
  have hJ : 0 ≤ J := graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK)
  let p := transverseSwap L L M
  let q := horizontalSwap L L M
  refine le_trans ?_ ((signedRatio_mul_le_flatBoth s t hJ p q).trans_eq
    (cycleMass_augment_eq_fkFreeAverage s t hJ (fun U => if FlatBoth s t p q U then 1 else 0)).symm)
  obtain ⟨hp,hq,_⟩ := signedRatio_rectangle K g M L L
  have h : d ≤ Real.exp (-seamLoss K g K M L L) :=
    Real.exp_le_exp.mpr (neg_le_neg (hm L (by omega) le_rfl).2)
  rw [sq]
  exact mul_le_mul (h.trans_eq hp.symm) (h.trans_eq hq.symm) hd.le (hd.le.trans (h.trans_eq hp.symm))

theorem exists_twoTarget_trials {g δ : ℝ} (hg : 0 < g) (hδ : 0 < δ) :
    let p := Real.exp (-2*g)
    ∃ m : ℕ, 1 ≤ m ∧ 2 * (1-p)^m + (1-p^2)^m < δ/4 := by
  intro p
  have hp : 0 < p := Real.exp_pos _
  have he : p ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr he)
    (sub_lt_self (1:ℝ) hp)
  have hv := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (pow_le_one₀ hp.le he))
    (sub_lt_self (1:ℝ) (pow_pos hp 2))
  exact ((eventually_ge_atTop 1).and (((hu.const_mul 2).add hv).eventually
    (gt_mem_nhds (by simpa using (show 0 < δ/4 by positivity))))).exists

theorem exists_lane_budget (K g : ℝ) {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ (J:ℝ) * (32 * Real.exp (8*K+2*g)) / N < δ/4 ∧
      ∀ ω : ℝ, 0 < ω → ∀ᶠ T : ℕ in atTop, 1 ≤ T ∧ 2 * (N:ℝ) / (12*T) < ω := by
  let C := (J:ℝ) * (32 * Real.exp (8*K+2*g))
  obtain ⟨N,hN⟩ := exists_nat_gt (C / (δ/4))
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt (by unfold C; positivity) hN
  refine ⟨N,by exact_mod_cast hn, (div_lt_iff₀ hn).mpr ?_,fun ω hω => ?_⟩
  · exact (div_lt_iff₀' (by positivity)).mp hN
  obtain ⟨n,h⟩ := exists_nat_gt (2*(N:ℝ) / ω)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with T ht ht'
  have he : (n:ℝ) ≤ T := by exact_mod_cast ht
  refine ⟨ht', (div_lt_iff₀ (by positivity)).mpr ?_⟩
  exact (div_lt_iff₀' hω).mp (h.trans_le (he.trans (by linarith [Nat.cast_nonneg (α := ℝ) T])))

end TFIMCKG
