module
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-! A short alternative to weighted noncommutative Lᵖ interpolation:
interpolate the *same* operator-valued heat flow in logarithmic time.
A rough half-plane estimate exp(B) and real-time contractivity imply
the analytic smoothing constant O(1+B) on every positive time. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Complex Set Metric HadamardThreeLines
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem ltUpper {g : ℂ→E} (hg : Differentiable ℂ g) (B : ℝ)
    (h0 : ∀z : ℂ,z.re=0 → ‖g z‖≤1)
    (h1 : ∀z : ℂ,0≤z.re → z.re≤1 → ‖g z‖≤Real.exp B)
    {z : ℂ} (hz : 0≤z.re) (hz' : z.re≤1) : ‖g z‖≤Real.exp (B*z.re) := by
  have h := norm_le_interp_of_mem_verticalClosedStrip' (f:=g) (a:=1) (b:=Real.exp B)
    (zero_lt_one : (0:ℝ)<1) (z:=z) (show z∈verticalClosedStrip 0 1 from ⟨hz,hz'⟩)
    hg.diffContOnCl (show BddAbove ((norm ∘ g) '' verticalClosedStrip 0 1) from
      ⟨Real.exp B,by rintro _ ⟨x,hx,rfl⟩;exact h1 x hx.1 hx.2⟩)
    (fun z hz=>h0 z hz) (fun z hz=>by
      change z.re=1 at hz
      exact h1 z (by rw [hz];norm_num) hz.le)
  simpa [←Real.exp_mul] using h

/-- A Cauchy bound for an entire vector-valued function on a vertical
strip; the boundary costs are encoded in natural logarithmic units. -/
theorem norm_deriv_zero_of_strip {g : ℂ→E} (hg : Differentiable ℂ g)
    {B : ℝ} (hB : 0≤B) (h0 : ∀z : ℂ,z.re=0 → ‖g z‖≤1)
    (h1 : ∀z : ℂ,|z.re|≤1 → ‖g z‖≤Real.exp B) : ‖deriv g 0‖≤Real.exp 1*(1+B) := by
  let r := (1+B)⁻¹
  have hr : 0<r := inv_pos.mpr (by linarith)
  have hr' : r≤1 := inv_le_one_of_one_le₀ (by linarith)
  have hBr : B*r≤1 := by change B*(1+B)⁻¹≤1;rw [←div_eq_mul_inv,div_le_one (by linarith)];linarith
  have hb (w : ℂ) (hw : w∈sphere 0 r) : ‖g w‖≤Real.exp 1 := by
    have hn : ‖w‖=r := by simpa only [mem_sphere,dist_zero_right] using hw
    have hw' : |w.re|≤r := hn ▸ abs_re_le_norm w
    have h (z : ℂ) (hz : 0≤z.re) (hz' : z.re≤1) := h1 z (by rwa [abs_of_nonneg hz])
    by_cases hw0 : 0≤w.re
    · have hx : w.re≤r := (le_abs_self _).trans hw'
      exact (ltUpper hg B h0 h hw0 (hx.trans hr')).trans
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hx hB).trans hBr))
    · let f := fun z : ℂ=>g (-z)
      have hf : Differentiable ℂ f := hg.comp differentiable_neg
      have hf0 (z : ℂ) (hz : z.re=0) : ‖f z‖≤1 := h0 (-z) (by simp [hz])
      have hf1 (z : ℂ) (hz : 0≤z.re) (hz' : z.re≤1) : ‖f z‖≤Real.exp B :=
        h1 (-z) (by simp only [neg_re,abs_neg,abs_of_nonneg hz];exact hz')
      have hx : (-w).re≤r := by simpa only [neg_re,abs_of_neg (lt_of_not_ge hw0)] using hw'
      have hh := ltUpper hf B hf0 hf1 (z:=-w) (by simp;linarith) (hx.trans hr')
      simpa [f] using hh.trans (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hx hB).trans hBr))
  have hh := norm_deriv_le_of_forall_mem_sphere_norm_le hr hg.diffContOnCl hb
  simpa [r,div_eq_mul_inv] using hh

/-- If an entire semigroup is contractive on the positive real ray and
bounded by exp(B) on the right half-plane in the target norm, its time
derivative has at most the factor e(1+B)/t. This statement is already
valid for values in the Banach space of operators. -/
theorem norm_deriv_mul_time_of_halfplane {f : ℂ→E} (hf : Differentiable ℂ f)
    {B : ℝ} (hB : 0≤B) (hreal : ∀s : ℝ,0<s→‖f s‖≤1)
    (hbound : ∀z : ℂ,0≤z.re → ‖f z‖≤Real.exp B) {s : ℝ} (hs : 0<s) :
    s*‖deriv f (s:ℂ)‖≤Real.exp 1*(1+B) := by
  let g := fun z : ℂ=>f ((s:ℂ)*Complex.exp (Complex.I*z))
  have hg : Differentiable ℂ g := by
    apply hf.comp
    fun_prop
  have h0 (z : ℂ) (hz : z.re=0) : ‖g z‖≤1 := by
    have h : Complex.I*z=(-z.im:ℝ) := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hz]
    change ‖f ((s:ℂ)*Complex.exp (Complex.I*z))‖≤1
    rw [h,←Complex.ofReal_exp,←Complex.ofReal_mul]
    exact hreal _ (mul_pos hs (Real.exp_pos _))
  have h1 (z : ℂ) (hz : |z.re|≤1) : ‖g z‖≤Real.exp B := by
    apply hbound
    have hz' := abs_le.mp hz
    have hcos : 0≤Real.cos z.re := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.exp_re,Complex.mul_im,Complex.I_re,Complex.I_im,one_mul,zero_add]
    positivity
  have h := norm_deriv_zero_of_strip hg hB h0 h1
  have ha : HasDerivAt (fun z : ℂ=>(s:ℂ)*Complex.exp (Complex.I*z)) ((s:ℂ)*Complex.I) 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).const_mul Complex.I).cexp.const_mul (s:ℂ))
  have he := (hf (s:ℂ)).hasDerivAt
  have he' : HasDerivAt g (((s:ℂ)*Complex.I) • deriv f (s:ℂ)) 0 := by
    simpa [g,Function.comp_def] using (show HasDerivAt f (deriv f (s:ℂ)) ((s:ℂ)*Complex.exp (Complex.I*0)) by simpa using he).scomp 0 ha
  rw [he'.deriv,norm_smul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real, Real.norm_eq_abs,abs_of_pos hs] at h
  exact h

end TFIMCKG
