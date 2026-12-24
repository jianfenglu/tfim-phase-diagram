module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
/-! ## Eventual scalar scale restrictions on all sufficiently large lattices -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Real
theorem critical_scales_eventually (C R d s0 : ℝ) (hR : 1≤R) (hd : 0<d) (hs : 0<s0) :
    ∀ᶠ L : ℕ in atTop, let u := (L:ℝ)+2; let t := Real.log u
      0<L ∧ 1≤t ∧ C≤u^2 ∧ 512/u≤s0 ∧ 100*(R+1)*t^2≤d*L := by
  have hcast : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun L : ℕ => (L:ℝ)+2) atTop atTop := by
    apply tendsto_atTop.mpr; intro x
    filter_upwards [hcast.eventually_ge_atTop x] with L h; linarith
  have hl := Real.tendsto_log_atTop.comp hu
  have he := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 2 one_ne_zero).comp hu
  have hδ : 0<d/(100*(R+1)) := by positivity
  have he' := he.eventually_lt_const hδ
  filter_upwards [eventually_ge_atTop (1:ℕ),hl.eventually_ge_atTop 1,hu.eventually_ge_atTop C,
    hu.eventually_ge_atTop (512/s0),he'] with L hL hlog hC hsx hscale
  have h := (Nat.cast_pos (α:=ℝ)).mpr (show 0<L by omega)
  change C≤(L:ℝ)+2 at hC
  change 512/s0≤(L:ℝ)+2 at hsx
  change Real.log ((L:ℝ)+2)^2/(1*((L:ℝ)+2)+ -2) < _ at hscale
  rw [show 1*((L:ℝ)+2)+ -2=(L:ℝ) by ring] at hscale
  refine ⟨by omega,hlog,by nlinarith [sq_nonneg (L:ℝ)],(div_le_iff₀ (by positivity)).mpr (by linarith [(div_le_iff₀ hs).mp hsx]),?_⟩
  have hh := (div_lt_div_iff₀ h (by positivity : 0<100*(R+1))).mp hscale
  linarith
end TFIMCKG
