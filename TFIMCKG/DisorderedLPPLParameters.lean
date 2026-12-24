module
public import TFIMCKG.DisorderedSafeSiteStaticInput
public import TFIMCKG.DisorderedStoppingAbsorption
public import Mathlib.Analysis.SpecialFunctions.Exp
/-! Uniform spatial and temporal parameters for the actual stopped mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology

/-- Local roster cap; the scalar estimate is only invoked at this actual cap. -/
def disorderedLPPLBranchCap (L : ℕ) : ℕ := 4*(L+1)

def disorderedLPPLBranchBound (K g C ξ : ℝ) (L : ℕ) : ℝ :=
  (2*(64*K*(2*C))*(1+6*ξ)+2*disorderedColumnReconstructionConstant K g)*
    Real.exp (-(L:ℝ)/(3*ξ))

structure DisorderedLPPLParameters (K g C ξ : ℝ) (k₀ : ℕ) where
  L : ℕ
  hL : 0<L
  p : ℝ
  hp : 0<p
  hp1 : p<1
  hLocal : disorderedLPPLBranchBound K g C ξ L≤p
  t : ℝ
  z : ℝ
  ht : 1<t
  htz : t≤z
  hGate : t*((1-p)+p*z^(disorderedLPPLBranchCap L))≤z
  ε : ℝ
  hε : 0<ε
  α : ℝ
  hα : 0<α
  M : ℝ
  hM : 0≤M
  absorption : ∀ r : ℕ,
    let n := r / disorderedLPPLBranchCap L
    let v := 2*Real.log (Real.cosh g)
    (k₀:ℝ)*(p*(disorderedLPPLBranchCap L:ℝ))^(n/2)*(1+Real.exp (v*ε*(n:ℝ)))+
      z^k₀*Real.exp (-(ε*Real.log t)*(n:ℝ)*((n/2:ℕ):ℝ))*
        (1+Real.exp (v*4*(r:ℝ)))≤M*Real.exp (-α*(r:ℝ))

theorem disorderedLPPLBranchBound_eventually_le (K g C ξ : ℝ) (hξ : 0<ξ) :
    ∀ᶠ L : ℕ in atTop,
      disorderedLPPLBranchBound K g C ξ L ≤ 1/(4*((disorderedLPPLBranchCap L:ℝ)+1)) := by
  let c := 3*ξ
  have hc : 0<c := by dsimp [c]; positivity
  let A := 2*(64*K*(2*C))*(1+6*ξ)+2*disorderedColumnReconstructionConstant K g
  let x (L : ℕ) := (L:ℝ)/c
  have hx : Tendsto x atTop atTop := by
    unfold x
    simpa only [div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (inv_pos.mpr hc)
  have h₁ : Tendsto (fun L=>x L*Real.exp (-x L)) atTop (𝓝 0) := by
    apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx).congr
    intro L
    simp [Function.comp_apply]
  have h₀ : Tendsto (fun L=>Real.exp (-x L)) atTop (𝓝 0) := by
    apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hx).congr
    intro L
    simp [Function.comp_apply]
  have h : Tendsto (fun L=>16*c*A*(x L*Real.exp (-x L))+
      20*A*Real.exp (-x L)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using
      ((tendsto_const_nhds.mul h₁ : Tendsto
        (fun L=>16*c*A*(x L*Real.exp (-x L))) atTop (𝓝 ((16*c*A)*0))).add
        (tendsto_const_nhds.mul h₀ : Tendsto
        (fun L=>20*A*Real.exp (-x L)) atTop (𝓝 ((20*A)*0))))
  have hone : (0:ℝ)<1 := by norm_num
  refine (h.eventually (gt_mem_nhds hone)).mono ?_
  intro L hL
  have hden : (0:ℝ)<4*((disorderedLPPLBranchCap L:ℝ)+1) := by positivity
  apply (le_div_iff₀ hden).mpr
  have hcx : c*x L=(L:ℝ) := by dsimp [x]; field_simp [hc.ne']
  calc
    _ = 16*c*A*(x L*Real.exp (-x L))+20*A*Real.exp (-x L) := by
      unfold disorderedLPPLBranchBound disorderedLPPLBranchCap
      push_cast
      rw [show -(L:ℝ)/(3*ξ)= -x L from by simp [x,c,neg_div]]
      rw [←hcx]
      change A*Real.exp (-x L)*(4*(4*(c*x L+1)+1))=_
      ring
    _ ≤ 1 := hL.le

theorem disorderedLPPLParameters_exists (K g C ξ : ℝ) (hξ : 0<ξ) (k₀ : ℕ) :
    Nonempty (DisorderedLPPLParameters K g C ξ k₀) := by
  obtain ⟨L,hL,hLocal⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (disorderedLPPLBranchBound_eventually_le K g C ξ hξ)).exists
  let b := disorderedLPPLBranchCap L
  let p := 1/(4*((b:ℝ)+1))
  have hb : 0<b := by dsimp [b,disorderedLPPLBranchCap]; omega
  have hp : 0<p := by dsimp [p]; positivity
  have hp1 : p<1 := by
    dsimp [p]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [Nat.cast_nonneg (α:=ℝ) b]
  have hq : 0<p*(b:ℝ) := mul_pos hp (by exact_mod_cast hb)
  have hq1 : p*(b:ℝ)<1 := by
    dsimp [p]
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [Nat.cast_nonneg (α:=ℝ) b]
  obtain ⟨t,z,ht,htz,hGate⟩ := disorderedGW_expGate_exists b p hp.le le_rfl
  let v := 2*Real.log (Real.cosh g)
  have hv : 0≤v := mul_nonneg (by norm_num) (Real.log_nonneg (Real.one_le_cosh g))
  have hz : 0≤z := (zero_lt_one.trans ht).le.trans htz
  obtain ⟨ε,α,M,hε,hα,hM,hAbs⟩ := disorderedStopping_spatial_absorption b hb
    (p*(b:ℝ)) t v (v*4) (k₀:ℝ) (z^k₀) hq hq1 ht hv (mul_nonneg hv (by norm_num))
    (Nat.cast_nonneg _) (pow_nonneg hz _)
  exact ⟨⟨L,hL,p,hp,hp1,hLocal,t,z,ht,htz,hGate,ε,hε,α,hα,M,hM,hAbs⟩⟩

theorem disorderedLPPLGridChoice_pos (L : ℕ) (ξ : ℝ) :
    0<disorderedGridChoice L ξ := by
  unfold disorderedGridChoice
  exact Nat.ceil_pos.mpr (Real.exp_pos _)

end TFIMCKG
