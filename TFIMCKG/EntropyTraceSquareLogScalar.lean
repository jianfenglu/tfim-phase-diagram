module
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A signed square-root variable regularizes the scalar entropy exactly
to a C¹ function, including at zero. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology

def entropyTraceSquareLog (x : ℝ) : ℝ := x^2*Real.log (x^2)
def entropyTraceSquareLogD (x : ℝ) : ℝ := 4*(x*Real.log x)+2*x

private theorem squareLog_eq (x : ℝ) :
    entropyTraceSquareLog x=2*x*(x*Real.log x) := by
  by_cases hx : x=0
  · simp [entropyTraceSquareLog,hx]
  unfold entropyTraceSquareLog
  rw [pow_two,Real.log_mul hx hx]
  ring

theorem entropyTraceSquareLogD_continuous : Continuous entropyTraceSquareLogD := by
  unfold entropyTraceSquareLogD
  exact (continuous_const.mul Real.continuous_mul_log).add (continuous_const.mul continuous_id)

theorem entropyTraceSquareLog_hasDeriv (x : ℝ) :
    HasDerivAt entropyTraceSquareLog (entropyTraceSquareLogD x) x := by
  rw [show entropyTraceSquareLog=fun z=>2*z*(z*Real.log z) from funext squareLog_eq]
  by_cases hx : x=0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope,show entropyTraceSquareLogD 0=0 by simp [entropyTraceSquareLogD]]
    have hEq : slope (fun z : ℝ=>2*z*(z*Real.log z)) 0 = fun z=>2*(z*Real.log z) := by
      funext z
      by_cases hz : z=0
      · simp [hz,slope]
      rw [slope_def_module]
      change (z-0)⁻¹*(2*z*(z*Real.log z)-2*0*(0*Real.log 0))=_
      simp only [sub_zero,mul_zero,zero_mul]
      field_simp [hz]
    rw [hEq]
    have hC : ContinuousAt (fun z : ℝ => (2:ℝ)*(z*Real.log z)) 0 :=
      (continuous_const.mul Real.continuous_mul_log).continuousAt
    exact (by simpa only [zero_mul,mul_zero] using hC.tendsto.mono_left nhdsWithin_le_nhds)
  · have h1 : HasDerivAt (fun z : ℝ=>2*z) 2 x := by
      convert (hasDerivAt_id x).const_mul (2:ℝ) using 1 <;> simp [mul_comm]
    convert h1.mul (Real.hasDerivAt_mul_log hx) using 1
    unfold entropyTraceSquareLogD
    ring

end TFIMCKG
