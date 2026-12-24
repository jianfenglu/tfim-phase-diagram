module
public import TFIMCKG.QuantumEntropyResolvent

/-! Compact resolvent integral for the faithful reference logarithm.
This part requires positivity only of the reference, not of the trial Y. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set MeasureTheory
open scoped Interval

def entropyPositiveLogIntegrand (x u : ℝ) : ℝ :=
  (x-1)/(1+u*(x-1))

theorem entropyPositiveLogDenom_pos {x u : ℝ} (hx : 0<x) (hu : u∈Icc (0:ℝ) 1) :
    0<1+u*(x-1) := by
  have he : 1+u*(x-1)=entropyResolventDenom x 1 u := by unfold entropyResolventDenom; ring
  rw [he]
  exact entropyResolventDenom_pos hx zero_lt_one hu

theorem entropyPositiveLogIntegrand_continuousOn {x : ℝ} (hx : 0<x) :
    ContinuousOn (entropyPositiveLogIntegrand x) (uIcc 0 1) := by
  unfold entropyPositiveLogIntegrand
  apply ContinuousOn.div continuousOn_const
  · fun_prop
  · intro u hu
    exact (entropyPositiveLogDenom_pos hx (by simpa only [uIcc_of_le zero_le_one] using hu)).ne'

theorem entropyPositiveLog_eq_integral {x : ℝ} (hx : 0<x) :
    Real.log x=∫ u in (0:ℝ)..1,entropyPositiveLogIntegrand x u := by
  let F (u : ℝ) := Real.log (1+u*(x-1))
  have hd (u : ℝ) (hu : u∈uIcc 0 1) :
      HasDerivAt F (entropyPositiveLogIntegrand x u) u := by
    have hp := entropyPositiveLogDenom_pos hx (by simpa only [uIcc_of_le zero_le_one] using hu)
    have hD : HasDerivAt (fun t : ℝ=>1+t*(x-1)) (x-1) u := by
      simpa only [id_eq,one_mul] using ((hasDerivAt_id u).mul_const (x-1)).const_add 1
    simpa only [F,entropyPositiveLogIntegrand,Function.comp_def,div_eq_mul_inv,mul_comm] using
      (Real.hasDerivAt_log hp.ne').comp u hD
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (entropyPositiveLogIntegrand_continuousOn hx).intervalIntegrable]
  simp [F]

/-- The scalar resolvent derivative is inverse-square, with the two
unit shifts canceling exactly. -/
theorem entropyPositiveLogIntegrand_hasDerivAt (x u : ℝ) (hx : 0<x) (hu : u∈Icc (0:ℝ) 1) :
    HasDerivAt (fun y=>entropyPositiveLogIntegrand y u) ((1+u*(x-1))⁻¹^2) x := by
  have hDen : HasDerivAt (fun y : ℝ=>1+u*(y-1)) u x := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id x).sub_const 1).const_mul u).const_add 1
  have hNZ := (entropyPositiveLogDenom_pos hx hu).ne'
  have hd := ((hasDerivAt_id x).sub_const 1).div hDen hNZ
  change HasDerivAt (fun y=>entropyPositiveLogIntegrand y u)
    ((1*(1+u*(x-1))-(x-1)*u)/(1+u*(x-1))^2) x at hd
  have he : (1+u*(x-1))⁻¹^2=(1*(1+u*(x-1))-(x-1)*u)/(1+u*(x-1))^2 := by
    field_simp [hNZ]; ring
  rwa [he]

end TFIMCKG
