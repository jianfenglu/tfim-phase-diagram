module
public import TFIMCKG.ExteriorClockTwoHalves
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The exact finite Bohr sum version of the scalar time multiplier.
Gaussian smoothing is removed using dominated convergence on [-1,1]. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

variable {ι : Type*} [Fintype ι]

def exteriorClockDefect (ω : ι→ℝ) (c : ι→ℂ) (v : ℝ) : ℂ :=
  ∑ j, (1-Complex.exp ((ω j:ℂ)/2))*c j*exteriorClockMode (ω j) v

def exteriorClockDampedIncrement (ω : ι→ℝ) (c : ι→ℂ) (t ε v : ℝ) : ℂ :=
  ∑ j, (Real.exp (-(max ε 0)*(ω j)^2):ℂ)*
    (Complex.exp (Complex.I*(t:ℂ)*(ω j:ℂ))-1)*c j*exteriorClockMode (ω j) v

theorem exterior_clock_mode_norm (ω v : ℝ) : ‖exteriorClockMode ω v‖=1 := by
  have h : (Complex.I*(v:ℂ)*(ω:ℂ)).re=0 := by
    rw [mul_assoc,Complex.I_mul_re,Complex.mul_im];simp
  simp only [exteriorClockMode,Complex.norm_exp,h,Real.exp_zero]

theorem exterior_clock_defect_bdd (ω : ι→ℝ) (c : ι→ℂ) (v : ℝ) :
    ‖exteriorClockDefect ω c v‖ ≤ ∑ j, ‖(1-Complex.exp ((ω j:ℂ)/2))*c j‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,exterior_clock_mode_norm,mul_one]

theorem exterior_clock_increment_bdd (ω : ι→ℝ) (c : ι→ℂ) (t ε v : ℝ) :
    ‖exteriorClockDampedIncrement ω c t ε v‖ ≤
      ∑ j, ‖(Complex.exp (Complex.I*(t:ℂ)*(ω j:ℂ))-1)*c j‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,exterior_clock_mode_norm,mul_one,mul_assoc,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg (le_max_right ε 0) (sq_nonneg (ω j))])

theorem exterior_clock_kernel_finite (ω : ι→ℝ) (c : ι→ℂ) (t ε v : ℝ) (hε : 0<ε) :
    exteriorClockConvolution (exteriorDampedKernel t ε 0) (exteriorClockDefect ω c) v =
      exteriorClockDampedIncrement ω c t ε v := by
  let k := exteriorDampedKernel t ε 0
  let B (j : ι) := (1-Complex.exp ((ω j:ℂ)/2))*c j
  change (∫ y : ℝ, k y * ∑ j, B j*exteriorClockMode (ω j) (v-y))=_
  simp_rw [Finset.mul_sum,mul_left_comm (k _) (B _)]
  have hk : Integrable k := exterior_damped_kernel_integrable t ε 0 hε (by simp [Real.pi_pos.le])
  have hI (j : ι) : Integrable (fun y : ℝ=> k y * exteriorClockMode (ω j) (v-y)) := by
    apply exterior_clock_convolution_slice_integrable k _ v 1 hk
    · exact (by unfold exteriorClockMode; fun_prop : Continuous (exteriorClockMode (ω j))).stronglyMeasurable
    · intro x; rw [exterior_clock_mode_norm]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    unfold exteriorClockDampedIncrement
    apply Finset.sum_congr rfl
    intro j _
    change B j * exteriorClockConvolution k (exteriorClockMode (ω j)) v=_
    rw [exterior_damped_kernel_action_mode t ε (ω j) v hε]
    have hS : exteriorDampedSymbol t ε 0 (ω j) =
        exteriorTimeMultiplier t (ω j) * (Real.exp (-ε*(ω j)^2):ℂ) := by
      unfold exteriorDampedSymbol exteriorDampedShiftIntegrand
      simp only [Complex.ofReal_zero,zero_mul,add_zero,Complex.exp_zero,mul_one]
      rw [Complex.ofReal_exp]
      push_cast
      simp
    rw [hS,max_eq_left hε.le]
    unfold B
    calc
      _ = (Real.exp (-ε*(ω j)^2):ℂ)*
          (exteriorTimeMultiplier t (ω j)*(1-Complex.exp ((ω j:ℂ)/2)))*
          c j*exteriorClockMode (ω j) v := by ring
      _ = _ := by rw [exterior_timeMultiplier_frequency]
  · intro j _
    exact (hI j).const_mul (B j)

theorem exterior_clock_sech_upper (x : ℝ) :
    exteriorClockSech x≤2*Real.exp (-(2*Real.pi)*|x|) := by
  have h : Real.exp (2*Real.pi*|x|) / 2 ≤ Real.cosh (2*Real.pi*x) := by
    rw [Real.cosh_eq]
    by_cases hx : 0≤x
    · rw [abs_of_nonneg hx]
      linarith only [Real.exp_pos (-(2*Real.pi*x))]
    · rw [abs_of_neg (lt_of_not_ge hx),show 2*Real.pi*(-x)= -(2*Real.pi*x) by ring]
      linarith only [Real.exp_pos (2*Real.pi*x)]
  calc
    exteriorClockSech x ≤ (Real.exp (2*Real.pi*|x|)/2)⁻¹ :=
      inv_anti₀ (by positivity) h
    _ = _ := by rw [inv_div,div_eq_mul_inv,←Real.exp_neg]; congr 2 <;> ring

theorem exterior_clock_weighted_sq (f : ℝ→ℂ) (x : ℝ) :
    ‖exteriorClockWeighted f x‖^2 = exteriorClockSech x * ‖f x‖^2 := by
  have h : 0≤ exteriorClockSech x := inv_nonneg.mpr (Real.cosh_pos _).le
  unfold exteriorClockWeighted
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt h]

theorem exterior_clock_weighted_memLp (f : ℝ→ℂ) (hf : StronglyMeasurable f) (M : ℝ)
    (hM : 0≤M) (hfB : ∀x,‖f x‖≤M) : MemLp (exteriorClockWeighted f) 2 volume := by
  have hS : Continuous exteriorClockSech := by
    unfold exteriorClockSech
    exact (by fun_prop : Continuous (fun x : ℝ=>Real.cosh (2*Real.pi*x))).inv₀ (fun x=> (Real.cosh_pos _).ne')
  have hF : StronglyMeasurable (exteriorClockWeighted f) :=
    (Complex.continuous_ofReal.comp hS.sqrt).stronglyMeasurable.mul hf
  apply (integrable_norm_rpow_iff hF.aestronglyMeasurable (p:=2) (by norm_num) (by norm_num)).mp
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,exterior_clock_weighted_sq]
  apply ((exterior_integrable_exp_abs (by positivity : 0<2*Real.pi)).const_mul (2*M^2)).mono'
  · simp only [pow_two]
    change AEStronglyMeasurable (exteriorClockSech * ((fun x => ‖f x‖) * fun x => ‖f x‖)) volume
    exact hS.aestronglyMeasurable.mul (hf.aestronglyMeasurable.norm.mul hf.aestronglyMeasurable.norm)
  · filter_upwards [] with x
    rw [Real.norm_of_nonneg (by unfold exteriorClockSech; positivity)]
    calc
      _ ≤ (2*Real.exp (-(2*Real.pi)*|x|))*M^2 := mul_le_mul (exterior_clock_sech_upper x)
        (pow_le_pow_left₀ (norm_nonneg _) (hfB x) 2) (sq_nonneg _) (by positivity)
      _ = _ := by ring

theorem exterior_clock_lpNorm_square {μ : Measure ℝ} {f : ℝ→ℂ}
    (hf : AEStronglyMeasurable f μ) :
    (lpNorm f 2 μ)^2 = ∫ x : ℝ, ‖f x‖^2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [show (2:ℝ)⁻¹=1/2 by norm_num,←Real.sqrt_eq_rpow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

def exteriorClockStripConstant (t : ℝ) : ℝ :=
  2*(Real.exp (2*Real.pi)*(2*Real.exp (2*Real.pi*|t|)*Real.exp ((2*Real.pi)^2)))

theorem exterior_clock_finite_damped_sq (ω : ι→ℝ) (c : ι→ℂ) (t ε : ℝ)
    (hε : 0<ε) (hε₁ : ε≤1) :
    (∫ v in Icc (-1:ℝ) 1, ‖exteriorClockDampedIncrement ω c t ε v‖^2) ≤
      (exteriorClockStripConstant t)^2 *
        (∫ v : ℝ, exteriorClockSech v * ‖exteriorClockDefect ω c v‖^2) := by
  let f := exteriorClockDefect ω c
  let g := exteriorClockDampedIncrement ω c t ε
  let μ : Measure ℝ := volume.restrict (Icc (-1:ℝ) 1)
  let M := ∑ j, ‖(1-Complex.exp ((ω j:ℂ)/2))*c j‖
  have hM : 0≤M := Finset.sum_nonneg fun _ _=>norm_nonneg _
  have hf : StronglyMeasurable f := (by unfold f exteriorClockDefect exteriorClockMode; fun_prop :
    Continuous f).stronglyMeasurable
  have hfB : ∀v,‖f v‖≤M := exterior_clock_defect_bdd ω c
  have hw := exterior_clock_weighted_memLp f hf M hM hfB
  obtain ⟨hg,h⟩ := exterior_clock_two_halves t ε hε hε₁ f hf M hM hfB
  have he : exteriorClockConvolution (exteriorDampedKernel t ε 0) f = g :=
    funext fun v => exterior_clock_kernel_finite ω c t ε v hε
  rw [he] at h hg
  have hh := ENNReal.toReal_mono (by
    exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hw.eLpNorm_ne_top)) h
  have hfL : lpNorm g 2 μ ≤ exteriorClockStripConstant t*lpNorm (exteriorClockWeighted f) 2 volume := by
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (by positivity : 0≤2*Real.exp (2*Real.pi*|t|)*Real.exp ((2*Real.pi)^2)),
      toReal_eLpNorm] at hh
    simpa only [exteriorClockStripConstant,μ,mul_assoc] using hh
  have hSq := pow_le_pow_left₀ (lpNorm_nonneg : 0≤lpNorm g 2 μ) hfL 2
  rw [mul_pow,exterior_clock_lpNorm_square hg.aestronglyMeasurable,
    exterior_clock_lpNorm_square hw.aestronglyMeasurable] at hSq
  simpa only [exterior_clock_weighted_sq] using hSq

theorem exterior_clock_finite_sq (ω : ι→ℝ) (c : ι→ℂ) (t : ℝ) :
    (∫ v in Icc (-1:ℝ) 1, ‖exteriorClockDampedIncrement ω c t 0 v‖^2) ≤
      (exteriorClockStripConstant t)^2 *
        (∫ v : ℝ, exteriorClockSech v * ‖exteriorClockDefect ω c v‖^2) := by
  let μ : Measure ℝ := volume.restrict (Icc (-1:ℝ) 1)
  let G (ε : ℝ) := ∫ v : ℝ, ‖exteriorClockDampedIncrement ω c t ε v‖^2 ∂μ
  let M := ∑ j, ‖(Complex.exp (Complex.I*(t:ℂ)*(ω j:ℂ))-1)*c j‖
  have hC : Continuous G := by
    apply continuous_of_dominated (bound := fun _ => M^2)
    · intro ε
      exact (by unfold exteriorClockDampedIncrement exteriorClockMode; fun_prop :
        Continuous (fun v => ‖exteriorClockDampedIncrement ω c t ε v‖^2)).aestronglyMeasurable
    · intro ε
      apply ae_of_all
      intro v
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (exterior_clock_increment_bdd ω c t ε v) 2
    · exact integrable_const _
    · apply ae_of_all
      intro v
      unfold exteriorClockDampedIncrement
      fun_prop
  have hlim : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (G 0)) :=
    hC.continuousAt.continuousWithinAt
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with ε hpos hlt
  exact exterior_clock_finite_damped_sq ω c t ε hpos hlt.le

end TFIMCKG
