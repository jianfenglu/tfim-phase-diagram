module
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Scalar time-shift multiplier for the finite-exponential defect.
Divided differences encode the removable singularity exactly. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter
open scoped Topology

def exteriorTimeMultiplier (t : ℝ) (z : ℂ) : ℂ :=
  -(dslope (fun u : ℂ => Complex.exp (Complex.I*(t:ℂ)*u)) 0 z) /
    dslope (fun u : ℂ => Complex.exp ((1/2:ℂ)*u)) 0 z

theorem exterior_timeMultiplier_of_ne (t : ℝ) {z : ℂ} (hz : z≠0) :
    exteriorTimeMultiplier t z=(Complex.exp (Complex.I*(t:ℂ)*z)-1)/(1-Complex.exp (z/2)) := by
  unfold exteriorTimeMultiplier
  simp only [dslope_of_ne _ hz,slope,sub_zero,smul_eq_mul,mul_zero,Complex.exp_zero,vsub_eq_sub]
  rw [←mul_neg,neg_sub]
  calc
    (z⁻¹*(1-Complex.exp (Complex.I*↑t*z)))/(z⁻¹*(Complex.exp ((1/2)*z)-1)) =
        (1-Complex.exp (Complex.I*↑t*z))/(Complex.exp ((1/2)*z)-1) := by
      exact mul_div_mul_left _ _ (inv_ne_zero hz)
    _=_ := by
      rw [show (1/2:ℂ)*z=z/2 by ring,
        show (1-Complex.exp (Complex.I*↑t*z))=-(Complex.exp (Complex.I*↑t*z)-1) by ring,
        show Complex.exp (z/2)-1 = -(1-Complex.exp (z/2)) by ring,neg_div_neg_eq]

private theorem exterior_exp_linear_differentiable (a : ℂ) :
    Differentiable ℂ (fun z : ℂ => Complex.exp (a*z)) := by fun_prop

private theorem exterior_deriv_exp_linear_zero (a : ℂ) :
    deriv (fun z : ℂ => Complex.exp (a*z)) 0=a := by
  have h := ((hasDerivAt_id (0:ℂ)).const_mul a).cexp
  simpa using h.deriv

theorem exterior_timeMultiplier_zero (t : ℝ) :
    exteriorTimeMultiplier t 0= -2*Complex.I*(t:ℂ) := by
  simp only [exteriorTimeMultiplier,dslope_same,exterior_deriv_exp_linear_zero]
  ring

private theorem exterior_exphalf_ne_one {z : ℂ} (hz : z≠0)
    (hstrip : |z.im|<4*Real.pi) : Complex.exp (z/2)≠1 := by
  intro he
  obtain ⟨j,hj⟩ := Complex.exp_eq_one_iff.mp he
  have hIm' : z.im=(j:ℝ)*(4*Real.pi) := by
    have he' := congrArg Complex.im (show z=(j:ℂ)*(4*Real.pi*Complex.I) by linear_combination 2*hj)
    simp [Complex.mul_im,Complex.mul_re] at he'
    linarith
  rw [hIm',abs_mul,abs_of_pos (by positivity : (0:ℝ)<4*Real.pi)] at hstrip
  have ha : |(j:ℝ)|<1 := by
    apply (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ)<4*Real.pi)).mp
    simpa only [mul_comm,one_mul,mul_one] using hstrip
  have hj0 : j=0 := by
    have h₁ : (-1:ℤ)<j := by exact_mod_cast (abs_lt.mp ha).1
    have h₂ : j<(1:ℤ) := by exact_mod_cast (abs_lt.mp ha).2
    omega
  apply hz
  rw [hj0,Int.cast_zero,zero_mul] at hj
  exact (div_eq_zero_iff.mp hj).resolve_right two_ne_zero

theorem exterior_timeMultiplier_differentiable {z : ℂ} (t : ℝ)
    (hstrip : |z.im|<4*Real.pi) : DifferentiableAt ℂ (exteriorTimeMultiplier t) z := by
  have hG (a : ℂ) : Differentiable ℂ (dslope (fun u : ℂ=>Complex.exp (a*u)) 0) := by
    apply differentiableOn_univ.mp
    exact (Complex.differentiableOn_dslope (univ_mem : (univ : Set ℂ)∈𝓝 (0:ℂ))).mpr
      (exterior_exp_linear_differentiable a).differentiableOn
  apply ((hG (Complex.I*(t:ℂ))).differentiableAt.neg.div
    (hG (1/2:ℂ)).differentiableAt)
  by_cases hz : z=0
  · simp [hz,dslope_same,exterior_deriv_exp_linear_zero]
  · have hD := exterior_exphalf_ne_one hz hstrip
    rw [dslope_of_ne _ hz,slope,sub_zero,smul_eq_mul,mul_zero,Complex.exp_zero,vsub_eq_sub,
      show (1/2:ℂ)*z=z/2 by ring]
    exact mul_ne_zero (inv_ne_zero hz) (sub_ne_zero.mpr hD)

theorem exterior_timeMultiplier_frequency (t x : ℝ) :
    exteriorTimeMultiplier t x*(1-Complex.exp ((x:ℂ)/2))=Complex.exp (Complex.I*(t:ℂ)*(x:ℂ))-1 := by
  by_cases hx : x=0
  · simp [hx]
  · have hcx : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx
    rw [exterior_timeMultiplier_of_ne t hcx, div_mul_cancel₀]
    exact sub_ne_zero.mpr (Ne.symm (exterior_exphalf_ne_one hcx (by simpa using (by positivity : (0:ℝ)<4*Real.pi))))

end TFIMCKG
