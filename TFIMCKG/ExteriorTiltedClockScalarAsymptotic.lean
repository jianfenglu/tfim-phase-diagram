module
public import TFIMCKG.ExteriorTiltedPhysical606
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! There is no unresolved asymptotic inequality behind the far low-clock
estimate: every logarithmic fourth-power clock is eventually negligible
against every positive power in the transported central LR profile. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Asymptotics

theorem exterior_tilt_low_clock_absorbs_polylog
    (q A C a ν : ℝ) (hq : 0≤q) (hA : 0<A) (hC : 0≤C) (ha : 0<a) (hν : 0<ν) :
    ∀ᶠ R : ℝ in atTop, ∀ell : ℝ,0≤ell → ell≤A*(Real.log R)^4 →
      ∀f : ℝ,f≤C*Real.exp (-a*R^ν) →
        Real.exp (q*ell)*(3*(ell+1)^2)*f≤3*C*Real.exp (-(a/2)*R^ν) := by
  let η := a/(2*((q+2)*A))
  have hqa : 0<(q+2)*A := mul_pos (by linarith) hA
  have hη : 0<η := div_pos ha (by positivity)
  have h := (isLittleO_log_rpow_rpow_atTop (4:ℝ) hν).bound hη
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with R hR hR₀
  intro ell hℓ hell f hf
  have hpow : (Real.log R)^4≤η*R^ν := by
    have hh : Real.log R ^ (4:ℝ)=(Real.log R)^4 := Real.rpow_natCast (Real.log R) 4
    rw [hh,Real.norm_of_nonneg (by positivity : 0≤(Real.log R)^4),
      Real.norm_of_nonneg (Real.rpow_nonneg hR₀ _)] at hR
    exact hR
  have hEta : ((q+2)*A)*η=a/2 := by unfold η; field_simp [hqa.ne']
  have hbudget : (q+2)*ell≤(a/2)*R^ν := by
    calc
      _ ≤ (q+2)*(A*(Real.log R)^4) := mul_le_mul_of_nonneg_left hell (by linarith)
      _ = ((q+2)*A)*(Real.log R)^4 := by ring
      _ ≤ ((q+2)*A)*(η*R^ν) := mul_le_mul_of_nonneg_left hpow hqa.le
      _ = _ := by rw [←mul_assoc,hEta]
  have hpol : (ell+1)^2≤Real.exp (2*ell) := by
    have hx := pow_le_pow_left₀ (by linarith : 0≤ell+1) (Real.add_one_le_exp ell) 2
    simpa only [pow_two,←Real.exp_add,two_mul] using hx
  calc
    _ ≤ Real.exp (q*ell)*(3*(ell+1)^2)*(C*Real.exp (-a*R^ν)) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ Real.exp (q*ell)*(3*Real.exp (2*ell))*(C*Real.exp (-a*R^ν)) := by gcongr
    _ = 3*C*Real.exp (((q+2)*ell)+(-a*R^ν)) := by
      rw [Real.exp_add,show (q+2)*ell=q*ell+2*ell by ring,Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by linarith only [hbudget])

/-- The eventual planar positive Grönwall exponent is bounded by any
small multiple of the stretched exponential power; its degree is 16
because the collar is a fourth power of a logarithm. -/
theorem exterior_tilt_planar_gronwall_absorbs
    (A C a ν : ℝ) (hA : 0<A) (hC : 0<C) (ha : 0<a) (hν : 0<ν) :
    ∀ᶠ R : ℝ in atTop, ∀ell : ℝ,0≤ell → ell≤A*(Real.log R)^4 →
      C*(1+(1+ell)^4)≤a*R^ν := by
  let B := C*(1+(1+A)^4)
  have hB : 0<B := by unfold B; positivity
  have hcoef : 0<a/B := div_pos ha hB
  have h := (isLittleO_log_rpow_rpow_atTop (16:ℝ) hν).bound hcoef
  have hl := Real.tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [h,hl,eventually_ge_atTop (0:ℝ)] with R hR hlog hR₀
  intro ell hℓ hell
  have hpow : (Real.log R)^16≤(a/B)*R^ν := by
    have hh : Real.log R ^ (16:ℝ)=(Real.log R)^16 := Real.rpow_natCast (Real.log R) 16
    rw [hh,Real.norm_of_nonneg (by positivity : 0≤(Real.log R)^16),
      Real.norm_of_nonneg (Real.rpow_nonneg hR₀ _)] at hR
    exact hR
  have hf₀ : (1:ℝ)≤(Real.log R)^4 := one_le_pow₀ hlog
  have hf₁ : (1:ℝ)≤(Real.log R)^16 := one_le_pow₀ hlog
  have hf : 1+ell≤(1+A)*(Real.log R)^4 := by
    nlinarith only [hf₀,hell]
  have hp : (1+ell)^4≤(1+A)^4*(Real.log R)^16 := by
    exact (pow_le_pow_left₀ (by linarith : 0≤1+ell) hf 4).trans_eq (by ring)
  calc
    _ ≤ C*((Real.log R)^16+(1+A)^4*(Real.log R)^16) :=
      mul_le_mul_of_nonneg_left (add_le_add hf₁ hp) hC.le
    _ = B*(Real.log R)^16 := by unfold B; ring
    _ ≤ B*((a/B)*R^ν) := mul_le_mul_of_nonneg_left hpow hB.le
    _ = _ := by field_simp [hB.ne']

end TFIMCKG
