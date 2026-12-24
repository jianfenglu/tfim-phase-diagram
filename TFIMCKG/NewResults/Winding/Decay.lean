module

public import TFIMCKG.NewResults.Mask.Remote
public import TFIMCKG.NewResults.Winding.Cuts
public import TFIMCKG.NewResults.Winding.Dyadic
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# Suppression of signed winding below the critical coupling

I.3.3, L4625–4636. Charge one open spatial edge at each of two
opposite cuts. Their time sums cancel both mesh denominators.
The fixed subcritical parameter is selected before the far scale.
-/

public section
namespace TFIMCKG
open Filter
open scoped Topology

variable {K g c C : ℝ} {M L : ℕ}

theorem winding_loss_bound (hK : 0 ≤ K) (hg : 0 < g) (hc : 0 < c)
    (hC : 0 ≤ C) (hL : 8 ≤ L)
    (hp : ∀ (x y : Site L) (s t : Fin (M+1)),
      disorderedIsingZeroTwoPoint (fkTrotterSrc (b := .periodic)) fkTrotterDst
        (fkTrotterCoupling K g) (x,s) (y,t) ≤
          C * Real.exp (-c * (rodBoxDistance .periodic x y : ℝ))) :
    1 - Real.exp (-seamLoss K g K M L L) ≤
      16 * (L*K) * (L*K) * (C * Real.exp (-(c/4*L))) := by
  have hJ : 0 ≤ graphFKCoupling (V := Site L) M
      (cylinderCoupling (w := L) (h := L) K K K) g :=
    graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK)
  have hl : 3 ≤ L := by omega
  have h₁ := fieldLogZ_twist_remote_le (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    hJ (heightCut L M L) (heightCut L M (L/2)) (heightCut_separate hl)
    (lowerHalf L M) (heightCut_xor hl) (by positivity : 0 ≤ C * Real.exp (-(c/4*L)))
  have hd : ∀ e, heightCut L M L e = true → ∀ f, heightCut L M (L/2) f = true →
      ∀ x, (x = graphFKSrc cylinderSrc e ∨ x = graphFKDst cylinderDst e) →
      ∀ y, (y = graphFKSrc cylinderSrc f ∨ y = graphFKDst cylinderDst f) →
      disorderedIsingZeroTwoPoint (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
        (graphFKCoupling M (cylinderCoupling K K K) g) x y ≤ C * Real.exp (-(c/4*L)) := by
    intro e he f hf x hx y hy
    rw [cylinderTwoPoint_eq hl]
    refine (hp x.1 y.1 x.2 y.2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
    have hs : (L:ℝ) ≤ 4 * (rodBoxDistance .periodic x.1 y.1 : ℝ) := by
      have := heightCut_distance hl e he f hf x hx y hy
      exact_mod_cast (show L ≤ 4 * rodBoxDistance .periodic x.1 y.1 by omega)
    linarith only [mul_le_mul_of_nonneg_left hs hc.le]
  specialize h₁ hd
  rw [heightCut_total K g M (by omega : 1 ≤ L) le_rfl,
    heightCut_total K g M (by omega : 1 ≤ L/2) (by omega),
    heightCut_last,transverseSwap_coupling] at h₁
  rw [seamLoss,neg_sub]
  exact h₁

private theorem winding_error_tendsto (K C : ℝ) (hc : 0 < c) :
    Tendsto (fun L : ℕ => 16 * (L*K) * (L*K) * (C * Real.exp (-(c/4*L)))) atTop (𝓝 0) := by
  have hx := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (by positivity : 0 < c/4)
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hx).const_mul
    (256*K^2*C / c^2)
  rw [mul_zero] at hh
  refine hh.congr fun n => ?_
  simp only [Function.comp_apply]
  field_simp
  ring

theorem subcritical_seamLoss (hBG : DisorderedBGPoissonFreeSharpness)
    (hK : 0 ≤ K) (hg : 0 < g) (hk : K < tfimThermalCriticalCoupling g) :
    ∀ᶠ L in atTop, ∀ᶠ M in atTop, seamLoss K g K M L L ≤ 1 := by
  obtain ⟨C,c,hC,hc,h⟩ := slabDonor_decay_of_BGPoissonFree hBG K g hK hg hk
  have he : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  filter_upwards [eventually_ge_atTop 8,(winding_error_tendsto K C hc).eventually_lt_const he]
    with L hL hsmall
  filter_upwards [h L .periodic] with M hm
  have hh := (winding_loss_bound hK hg hc hC.le hL hm).trans hsmall.le
  rwa [sub_le_sub_iff_left,Real.exp_le_exp,neg_le_neg_iff] at hh

theorem SquarePressureBound.critical (hd : SquarePressureBound (tfimThermalCriticalCoupling g) g C)
    (hBG : DisorderedBGPoissonFreeSharpness) (hC : 0 ≤ C) (hg : 0 < g) (L : ℕ) :
    ∀ᶠ M in atTop, SquareEstimates (tfimThermalCriticalCoupling g) g M L (C+2) :=
  hd.estimates hC (tfim_thermalCriticalCoupling_pos hg.le) hg
    (fun _ hk hlt => subcritical_seamLoss hBG hk hg hlt) L

end TFIMCKG
