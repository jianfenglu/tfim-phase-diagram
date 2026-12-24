module
public import TFIMCKG.ExteriorClockHalfLine

/-! The regularized clock estimate on the two exponentially tilted
half-lines, with an exact partition and no far-tail approximation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set
open scoped ENNReal

theorem exterior_clock_convolution_slice_integrable (k f : ℝ→ℂ) (v M : ℝ)
    (hk : Integrable k) (hf : StronglyMeasurable f) (hM : ∀x,‖f x‖≤M) :
    Integrable (fun y=>k y*f (v-y)) := by
  have hf' : StronglyMeasurable (fun y : ℝ=> f (v-y)) := hf.comp_measurable (by fun_prop)
  apply (hk.norm.mul_const M).mono' (hk.aestronglyMeasurable.mul hf'.aestronglyMeasurable)
  apply ae_of_all
  intro y
  change ‖k y*f (v-y)‖≤‖k y‖*M
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

theorem exterior_clock_two_halves (t ε : ℝ) (hε : 0<ε) (hε₁ : ε≤1)
    (f : ℝ→ℂ) (hf : StronglyMeasurable f) (M : ℝ) (hM : 0≤M) (hfB : ∀x,‖f x‖≤M) :
    let D := exteriorClockConvolution (exteriorDampedKernel t ε 0) f
    let μ := volume.restrict (Icc (-1:ℝ) 1)
    let C := 2*Real.exp (2*Real.pi*|t|)*Real.exp ((2*Real.pi)^2)
    MemLp D 2 μ ∧ eLpNorm D 2 μ ≤
      2*((ENNReal.ofReal (Real.exp (2*Real.pi))*ENNReal.ofReal C)*
        eLpNorm (exteriorClockWeighted f) 2 volume) := by
  intro D μ C
  let k := exteriorDampedKernel t ε 0
  let f₁ := (Ici (0:ℝ)).indicator f
  let f₂ := (Iio (0:ℝ)).indicator f
  let D₁ := exteriorClockConvolution k f₁
  let D₂ := exteriorClockConvolution k f₂
  have hh₁ : ∀x∈Ici (0:ℝ), ((-1)*(2*Real.pi))*x=-(2*Real.pi)*|x| := by
    intro x hx
    rw [abs_of_nonneg hx]
    ring
  have hh₂ : ∀x∈Iio (0:ℝ), ((1:ℝ)*(2*Real.pi))*x=-(2*Real.pi)*|x| := by
    intro x hx
    rw [abs_of_neg hx]
    ring
  obtain ⟨h₁,b₁⟩ := exterior_clock_single_half t ε (-1) hε hε₁ (Or.inr rfl)
    f hf M hM hfB _ measurableSet_Ici hh₁
  obtain ⟨h₂,b₂⟩ := exterior_clock_single_half t ε 1 hε hε₁ (Or.inl rfl)
    f hf M hM hfB _ measurableSet_Iio hh₂
  have hsum (x : ℝ) : f x=f₁ x+f₂ x := by
    by_cases hx : 0≤x
    · simp [f₁,f₂,hx,not_lt.mpr hx]
    · simp [f₁,f₂,hx,lt_of_not_ge hx]
  have hk : Integrable k := exterior_damped_kernel_integrable t ε 0 hε (by simp [Real.pi_pos.le])
  have hB₁ (x : ℝ) : ‖f₁ x‖≤M := by
    by_cases hx : 0≤x <;> simp [f₁,hx,hM,hfB x]
  have hB₂ (x : ℝ) : ‖f₂ x‖≤M := by
    by_cases hx : x<0 <;> simp [f₂,hx,hM,hfB x]
  have hD : D=D₁+D₂ := by
    funext v
    change (∫y:ℝ,k y*f (v-y))=(∫y:ℝ,k y*f₁ (v-y))+(∫y:ℝ,k y*f₂ (v-y))
    simp_rw [hsum,mul_add]
    exact integral_add (exterior_clock_convolution_slice_integrable k f₁ v M hk (hf.indicator measurableSet_Ici) hB₁)
      (exterior_clock_convolution_slice_integrable k f₂ v M hk (hf.indicator measurableSet_Iio) hB₂)
  rw [hD]
  refine ⟨h₁.add h₂,?_⟩
  calc
    _ ≤ eLpNorm D₁ 2 μ + eLpNorm D₂ 2 μ :=
      eLpNorm_add_le (by norm_num)
    _ ≤ _ := by rw [two_mul]; exact add_le_add b₁ b₂

end TFIMCKG
