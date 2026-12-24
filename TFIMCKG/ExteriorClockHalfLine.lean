module
public import TFIMCKG.ExteriorClockConvolutionBound

/-! Half-line exponential localization, retaining exactly sech(2πv)
in the input and the interval [-1,1] in the output. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped ENNReal

def exteriorClockSech (x : ℝ) : ℝ := (Real.cosh (2*Real.pi*x))⁻¹

def exteriorClockWeighted (f : ℝ→ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt (exteriorClockSech x):ℂ)*f x

theorem exterior_clock_exp_le_sqrt_sech (x : ℝ) :
    Real.exp (-(2*Real.pi)*|x|)≤Real.sqrt (exteriorClockSech x) := by
  have hA : -2*Real.pi*x ≤ 2*Real.pi*|x| := by
    calc
      _ = (2*Real.pi)*(-x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (neg_le_abs x) (by positivity)
  have hB : 2*Real.pi*x ≤ 2*Real.pi*|x| :=
    mul_le_mul_of_nonneg_left (le_abs_self x) (by positivity)
  have hC : Real.cosh (2*Real.pi*x) ≤ Real.exp (2*Real.pi*|x|) := by
    rw [Real.cosh_eq]
    rw [show -(2*Real.pi*x) = -2*Real.pi*x by ring]
    have h := Real.exp_le_exp.mpr hA
    have h' := Real.exp_le_exp.mpr hB
    linarith only [h,h']
  have hD : (Real.exp (2*Real.pi*|x|))⁻¹ ≤ exteriorClockSech x :=
    inv_anti₀ (Real.cosh_pos _) hC
  rw [←Real.exp_neg] at hD
  apply (Real.le_sqrt (Real.exp_nonneg _) (inv_nonneg.mpr (Real.cosh_pos _).le)).mpr
  calc
    _ = Real.exp (-(2*Real.pi)*|x|+ -(2*Real.pi)*|x|) := by rw [pow_two,Real.exp_add]
    _ ≤ Real.exp (-(2*Real.pi*|x|)) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (abs_nonneg x)])
    _ ≤ _ := hD

theorem exterior_clock_single_half (t ε σ : ℝ) (hε : 0<ε) (hε₁ : ε≤1)
    (hσ : σ=1 ∨ σ= -1) (f : ℝ→ℂ) (hf : StronglyMeasurable f) (M : ℝ)
    (hM : 0≤M) (hfB : ∀x,‖f x‖≤M) (s : Set ℝ) (hs : MeasurableSet s)
    (hsign : ∀x∈s, (σ*(2*Real.pi))*x=-(2*Real.pi)*|x|) :
    let D := exteriorClockConvolution (exteriorDampedKernel t ε 0) (s.indicator f)
    let μ := volume.restrict (Icc (-1:ℝ) 1)
    let C := 2*Real.exp (2*Real.pi*|t|)*Real.exp ((2*Real.pi)^2)
    MemLp D 2 μ ∧ eLpNorm D 2 μ ≤ (ENNReal.ofReal (Real.exp (2*Real.pi))*ENNReal.ofReal C)*
      eLpNorm (exteriorClockWeighted f) 2 volume := by
  intro D μ C
  let a := σ*(2*Real.pi)
  let fₐ (x : ℝ) := (Real.exp (a*x):ℂ)*s.indicator f x
  have ha : |a|≤2*Real.pi := by
    rcases hσ with (rfl|rfl) <;> simp [a,abs_of_pos (by positivity : 0<2*Real.pi)]
  have hfm : StronglyMeasurable fₐ := ((by fun_prop : Continuous (fun x : ℝ => (Real.exp (a*x):ℂ))).stronglyMeasurable).mul
    (hf.indicator hs)
  have hfe (x : ℝ) : ‖fₐ x‖≤M*Real.exp (-(2*Real.pi)*|x|) := by
    unfold fₐ
    by_cases hx : x∈s
    · rw [indicator_of_mem hx,hsign x hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),mul_comm]
      exact mul_le_mul_of_nonneg_right (hfB x) (Real.exp_nonneg _)
    · simp [indicator_of_notMem hx,mul_nonneg hM (Real.exp_nonneg _)]
  have hfₐ : Integrable fₐ := ((exterior_integrable_exp_abs (by positivity : 0<2*Real.pi)).const_mul M).mono'
    hfm.aestronglyMeasurable (ae_of_all _ hfe)
  have hfₐB (x : ℝ) : ‖fₐ x‖≤M :=
    (hfe x).trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (abs_nonneg x)])))
  have hₐ := exterior_clock_bounded_integrable_memLp fₐ hfₐ M hfₐB
  have hw : eLpNorm fₐ 2 volume≤eLpNorm (exteriorClockWeighted f) 2 volume := by
    apply eLpNorm_mono hfm.aestronglyMeasurable
    intro x
    by_cases hx : x∈s
    · simp only [fₐ,a,indicator_of_mem hx,hsign x hx,exteriorClockWeighted,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _),Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (exterior_clock_exp_le_sqrt_sech x) (norm_nonneg _)
    · simp only [fₐ,indicator_of_notMem hx,mul_zero,norm_zero,norm_nonneg]
  obtain ⟨hconv,hbound⟩ := exterior_damped_clock_convolution_bound t ε σ hε hε₁ hσ fₐ hfm hfₐ hₐ M hM hfₐB
  let Z := exteriorClockConvolution (exteriorDampedKernel t ε a) fₐ
  have hZ (x : ℝ) : Z x = (Real.exp (a*x):ℂ)*D x :=
    exterior_damped_convolution_tilted t ε a x hε ha (s.indicator f)
  have hD (x : ℝ) : D x=(Real.exp (-a*x):ℂ)*Z x := by
    rw [hZ,←mul_assoc,←Complex.ofReal_mul,←Real.exp_add,show -a*x+a*x=0 by ring,
      Real.exp_zero,Complex.ofReal_one,one_mul]
  have hDm : AEStronglyMeasurable D μ := by
    have he : D = fun x : ℝ => (Real.exp (-a*x):ℂ)*Z x := funext hD
    rw [he]
    exact ((by fun_prop : Continuous (fun x : ℝ => (Real.exp (-a*x):ℂ))).aestronglyMeasurable).mul
      (hconv.restrict _).aestronglyMeasurable
  have hde : ∀ᵐ x ∂μ, ‖D x‖≤Real.exp (2*Real.pi)*‖Z x‖ := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with x hx
    rw [hD,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (norm_nonneg _)
    have hx' : |x|≤1 := abs_le.mpr hx
    calc
      _ ≤ |-a*x| := le_abs_self _
      _ = |a| * |x| := by rw [abs_mul,abs_neg]
      _ ≤ _ := by simpa using mul_le_mul ha hx' (abs_nonneg _) (by positivity)
  have hDn := (hconv.restrict (Icc (-1:ℝ) 1)).of_le_mul hDm hde
  refine ⟨hDn,?_⟩
  calc
    _ ≤ eLpNorm (Real.exp (2*Real.pi) • Z) 2 μ := eLpNorm_mono_ae hDm (hde.mono fun _ hx => by
      simpa only [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _),Complex.norm_real] using hx)
    _ ≤ ENNReal.ofReal (Real.exp (2*Real.pi))*eLpNorm Z 2 volume := by
      rw [eLpNorm_const_smul,Real.enorm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (hbound.trans (mul_le_mul' le_rfl hw))

end TFIMCKG
