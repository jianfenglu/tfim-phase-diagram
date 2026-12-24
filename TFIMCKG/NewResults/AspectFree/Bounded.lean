module

public import TFIMCKG.NewResults.AspectFree.Fixed
public import TFIMCKG.NewResults.AspectFree.Growth
public import TFIMCKG.NewResults.AspectFree.Trace
public import TFIMCKG.NewResults.Packing.Tail

/-!
# Uniform free winding at bounded aspect

Appendix J.3.6, p. 126, L5055–5065. Widen from the largest multiple
of the reference aspect that fits in the given width. Propagate the
odd mass by log-convexity, with a trace upper bound at the half height.
For the physical lower bound the mesh can depend on both side lengths.
-/

public section
namespace TFIMCKG
open Filter

theorem free_winding_of_oddMass_lower {w M h : ℕ} {K g C b : ℝ}
    (S : TransferSpectrum (cylinderTransfer K g 0 w M))
    (hh : 1 ≤ h) (hC : 0 < C) (hb : 0 < b)
    (ht : 1 + ∑ i, S.ratio i ^ h ≤ C) (ho : b ≤ S.oddMass (reverseColumn w M) h) :
    2*b/C ≤ 1 - Real.exp (-seamLoss K g 0 M w h) := by
  rw [S.oddMass_eq hh] at ho
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (S.mass_nonneg h)
  rw [div_le_iff₀ hC]
  refine (show 2*b ≤ (1 - Real.exp (-seamLoss K g 0 M w h)) *
      (1 + ∑ i, S.ratio i ^ h) by linarith only [ho]).trans ?_
  exact mul_le_mul_of_nonneg_left ht
    (nonneg_of_mul_nonneg_left (by linarith only [ho,hb]) hp)

theorem critical_free_winding_large_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) (A : ℕ) :
    let K := tfimThermalCriticalCoupling g
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ w : ℕ in atTop, ∀ h : ℕ, 5 ≤ h → w ≤ A*h → h ≤ A*w →
      ∀ᶠ M : ℕ in atTop, c ≤ 1 - Real.exp (-seamLoss K g 0 M w h) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨k,hk,δ,hδ,hfixed⟩ := critical_fixed_free_winding_of_inputs hBG g hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp hfixed
  obtain ⟨C,hC,htrace⟩ := critical_free_trace_of_inputs hBG g hg (4*k)
  obtain ⟨D,hD,hend⟩ := critical_free_trace_of_inputs hBG g hg A
  obtain ⟨b,hb,hodd⟩ := TransferSpectrum.exists_oddMass_lower (half_pos hδ) hC (A*(4*k))
  refine ⟨2*b/D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((N+10)*k)] with w hw h hh hwh hhw
  let m := w/k
  let n := m/2
  have hm : N+10 ≤ m := (Nat.le_div_iff_mul_le hk).mpr hw
  have hn : 5 ≤ n := by unfold n; omega
  have hw' : w ≤ 4*k*n := by
    calc
      w ≤ k * (m+1) := (Nat.lt_mul_div_succ w hk).le
      _ ≤ k * (4*n) := Nat.mul_le_mul_left _ (by unfold n; omega)
      _ = _ := by ring
  have hh' : h ≤ A * (4*k)*n := by
    rw [mul_assoc A]
    exact hhw.trans (Nat.mul_le_mul_left _ hw')
  filter_upwards [(hN m (by omega)).1,htrace w n hn hw',hend w h hh hwh] with M hd ht hu
  obtain ⟨S⟩ := exists_cylinderSpectrum hK g 0 w M
  have hδ' : δ ≤ 1 - Real.exp (-seamLoss K g 0 M w m) :=
    hd.trans (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
      (seamLoss_free_mono hK hg M m (Nat.div_mul_le_self w k)))) 1)
  have hlow := hδ'.trans (S.twist_le_odd (by omega : 1 ≤ m))
  refine free_winding_of_oddMass_lower S (by omega) hD hb (hu S) ?_
  exact hodd S (reverseColumn_involutive w M) (cylinderTransfer_power_reverse K g 0)
    n m h (by unfold n; omega) hh' (by linarith only [hlow])
      ((S.oddMass_le (by omega : 1 ≤ n)).trans ((le_add_of_nonneg_left zero_le_one).trans (ht S)))

/-- Equation (J.11), with the same constant on each sufficiently fine
mesh. The bound also holds at heights one and two. -/
theorem critical_free_winding_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) (A : ℕ) :
    let K := tfimThermalCriticalCoupling g
    ∃ c : ℝ, 0 < c ∧ ∀ w h : ℕ, 1 ≤ w → 1 ≤ h → w ≤ A*h → h ≤ A*w →
      (∀ᶠ M : ℕ in atTop, c ≤ 1 - Real.exp (-seamLoss K g 0 M w h)) ∧
      c ≤ 1 - Real.exp (-thermalSeamLoss K g 0 w h) := by
  intro K
  have hK : 0 < K := tfim_thermalCriticalCoupling_pos hg.le
  obtain ⟨c,hc,hlarge⟩ := critical_free_winding_large_of_inputs hBG g hg A
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlarge
  obtain ⟨d,hd,hshort⟩ := exists_free_winding_lower_of_height_le hK hg (A*N+5)
  refine ⟨min c d,lt_min hc hd,fun w h hw hh ha ha' => ?_⟩
  suffices ht : ∀ᶠ M : ℕ in atTop, min c d ≤ 1 - Real.exp (-seamLoss K g 0 M w h) from
    ⟨ht,ge_of_tendsto ((seamLoss_tendsto K g 0 hg w h).neg.rexp.const_sub 1) ht⟩
  by_cases he : h ≤ A*N+5
  · exact Eventually.of_forall fun M => (min_le_right c d).trans ((hshort w h hw hh he).1 M)
  have hw' : N ≤ w := by
    by_contra! hl
    have := Nat.mul_le_mul_left A hl.le
    omega
  exact (hN w hw' h (by omega) ha ha').mono fun _ hM => (min_le_left c d).trans hM

/-- The aspect parameter may be any positive real. -/
theorem critical_free_winding_real_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) {A : ℝ} (hA : 0 < A) :
    let K := tfimThermalCriticalCoupling g
    ∃ c : ℝ, 0 < c ∧ ∀ w h : ℕ, 1 ≤ w → 1 ≤ h → (w:ℝ)/h ∈ Set.Icc A⁻¹ A →
      (∀ᶠ M : ℕ in atTop, c ≤ 1 - Real.exp (-seamLoss K g 0 M w h)) ∧
      c ≤ 1 - Real.exp (-thermalSeamLoss K g 0 w h) := by
  intro K
  obtain ⟨c,hc,hw⟩ := critical_free_winding_of_inputs hBG g hg ⌈A⌉₊
  refine ⟨c,hc,fun w h hw' hh ha => hw w h hw' hh ?_ ?_⟩
  · exact_mod_cast (div_le_iff₀ (by positivity : 0 < (h:ℝ))).mp
      (ha.2.trans (Nat.le_ceil _))
  · have hl := (le_div_iff₀ (by positivity : 0 < (h:ℝ))).mp ha.1
    exact_mod_cast ((inv_mul_le_iff₀ hA).mp hl).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg w))

end TFIMCKG
