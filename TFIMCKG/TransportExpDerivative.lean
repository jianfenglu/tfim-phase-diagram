module
public import TFIMCKG.RegionalDuhamel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Exact noncommutative Duhamel derivative of the exponential.
This is the analytic input for the non-temperature interaction ramp. -/
@[expose] public noncomputable section
namespace TFIMCKG

open Filter Set NormedSpace
open scoped Interval Topology

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

theorem transportExp_sub_eq_duhamel (A B : E) :
    exp A - exp B = ∫ u in (0:ℝ)..1, exp (u • A) * (A-B) * exp ((1-u) • B) := by
  let f (u : ℝ) := exp (u • A) * exp ((1-u) • B)
  let Z (u : ℝ) := exp (u • A) * (A-B) * exp ((1-u) • B)
  have hd (u : ℝ) : HasDerivAt f (Z u) u := by
    have h₁ := hasDerivAt_exp_smul_const A u
    have h₂ := (hasDerivAt_exp_smul_const' B (1-u)).scomp u
      ((hasDerivAt_id u).const_sub 1)
    convert h₁.mul h₂ using 1
    · rfl
    · simp [Z,sub_mul,mul_sub,mul_assoc]
      abel
  have hExp : Continuous (exp : E → E) := by
    let _ : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
    exact exp_continuous
  have hc : Continuous Z :=
    ((hExp.comp (continuous_id.smul continuous_const)).mul continuous_const).mul
      (hExp.comp ((continuous_const.sub continuous_id).smul continuous_const))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 1)
  simpa [f,Z] using h.symm

theorem transportExp_line_hasDerivAt_zero (A B : E) :
    HasDerivAt (fun s : ℝ => exp (A+s • B))
      (∫ u in (0:ℝ)..1, exp (u • A) * B * exp ((1-u) • A)) 0 := by
  let f (s : ℝ) := exp (A+s • B)
  let F (s u : ℝ) := exp (u • (A+s • B)) * B * exp ((1-u) • A)
  let G (s : ℝ) := ∫ u in (0:ℝ)..1,F s u
  have hF : Continuous (Function.uncurry F) := by
    have hExp : Continuous (exp : E → E) := by
      let _ : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
      exact exp_continuous
    exact ((hExp.comp (continuous_snd.smul
      (continuous_const.add (continuous_fst.smul continuous_const)))).mul continuous_const).mul
      (hExp.comp ((continuous_const.sub continuous_snd).smul continuous_const))
  have hG : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  have hΔ (s : ℝ) : f s-f 0 = s • G s := by
    dsimp [f,G]
    simp only [zero_smul,add_zero]
    rw [transportExp_sub_eq_duhamel]
    have he : A + s • B - A = s • B := by abel
    rw [he,←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [F,mul_smul_comm,smul_mul_assoc]
  have he : slope f 0 =ᶠ[𝓝[≠] (0:ℝ)] G := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s ≠ 0 := hs
    rw [slope_def_module,sub_zero,hΔ,smul_smul,inv_mul_cancel₀ hne,one_smul]
  have h0 : G 0 = ∫ u in (0:ℝ)..1, exp (u • A) * B * exp ((1-u) • A) := by
    simp [G,F]
  rw [←h0]
  exact hasDerivAt_iff_tendsto_slope.mpr ((hG.continuousAt.continuousWithinAt).congr' he.symm)

/-- Duhamel derivative along any differentiable path. No commutation of
the instantaneous Hamiltonian and its derivative is required. -/
theorem transportExp_path_hasDerivAt (H : ℝ → E) (dH : E) (s : ℝ)
    (hH : HasDerivAt H dH s) :
    HasDerivAt (fun t => exp (H t))
      (∫ u in (0:ℝ)..1, exp (u • H s) * dH * exp ((1-u) • H s)) s := by
  let F (p : E×E) (u : ℝ) := exp (u • p.1) * p.2 * exp ((1-u) • H s)
  let G (p : E×E) := ∫ u in (0:ℝ)..1,F p u
  have hF : Continuous (Function.uncurry F) := by
    have hExp : Continuous (exp : E → E) := by
      let _ : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
      exact exp_continuous
    exact ((hExp.comp (continuous_snd.smul (continuous_fst.comp continuous_fst))).mul
      (continuous_snd.comp continuous_fst)).mul
      (hExp.comp ((continuous_const.sub continuous_snd).smul continuous_const))
  have hG : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1
  have he : slope (fun t => exp (H t)) s =ᶠ[𝓝[≠] s] fun t => G (H t,slope H s t) := by
    filter_upwards with t
    rw [slope_def_module,transportExp_sub_eq_duhamel]
    change (t-s)⁻¹ • (∫ u in (0:ℝ)..1,
        exp (u • H t) * (H t-H s) * exp ((1-u) • H s)) = G (H t,slope H s t)
    rw [←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [F,slope_def_module,mul_smul_comm,smul_mul_assoc]
  have hlim := hG.continuousAt.tendsto.comp <|
    hH.continuousAt.continuousWithinAt.prodMk_nhds (hasDerivAt_iff_tendsto_slope.mp hH)
  exact hasDerivAt_iff_tendsto_slope.mpr (hlim.congr' he.symm)

end TFIMCKG
