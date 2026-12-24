module
public import TFIMCKG.CriticalDarkGaussianGradient
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all TFIMCKG.GaussianLocalParent

/-! The exact positive auxiliary clock measure. The finite Pauli
index uses counting measure, not normalized averaging. Its continuous
density is exactly the two physical factors in the parent. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped NNReal ENNReal BigOperators

def criticalGaussianClockDensity (v : ℝ×ℝ) : ℝ≥0 :=
  Real.toNNReal (gaussianParentTimeWeight v.1*gaussianWeight v.2)

theorem criticalGaussianClockDensity_measurable : Measurable criticalGaussianClockDensity := by
  unfold criticalGaussianClockDensity
  have h : Continuous gaussianWeight := by unfold gaussianWeight; fun_prop
  exact ((continuous_gaussianParentTimeWeight.comp continuous_fst).mul (h.comp continuous_snd)).measurable.real_toNNReal

theorem criticalGaussianClockDensity_coe (v : ℝ×ℝ) :
    (criticalGaussianClockDensity v:ℝ)=gaussianParentTimeWeight v.1*gaussianWeight v.2 := by
  exact Real.coe_toNNReal _ (mul_nonneg (gaussianParentTimeWeight_pos _).le (gaussianWeight_pos _).le)

def criticalGaussianClockMeasure : Measure (ℝ×ℝ) :=
  (volume : Measure (ℝ×ℝ)).withDensity (fun v=>(criticalGaussianClockDensity v:ℝ≥0∞))

instance criticalGaussianClockSFinite : SFinite criticalGaussianClockMeasure := by
  unfold criticalGaussianClockMeasure
  infer_instance

def criticalGaussianPauliClockMeasure : Measure (Fin 3×(ℝ×ℝ)) :=
  Measure.count.prod criticalGaussianClockMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem criticalGaussianClock_integrable_iff (F : ℝ×ℝ→E) :
    Integrable F criticalGaussianClockMeasure ↔
      Integrable (fun p=>(gaussianParentTimeWeight p.1*gaussianWeight p.2)•F p) := by
  unfold criticalGaussianClockMeasure
  rw [integrable_withDensity_iff_integrable_coe_smul criticalGaussianClockDensity_measurable]
  simp only [criticalGaussianClockDensity_coe]

omit [CompleteSpace E] in
theorem criticalGaussianClock_integral_eq (F : ℝ×ℝ→E) :
    (∫ p,F p ∂criticalGaussianClockMeasure)=
      ∫ p,(gaussianParentTimeWeight p.1*gaussianWeight p.2)•F p := by
  unfold criticalGaussianClockMeasure
  rw [integral_withDensity_eq_integral_smul criticalGaussianClockDensity_measurable]
  simp only [NNReal.smul_def,criticalGaussianClockDensity_coe]

omit [CompleteSpace E] in
theorem criticalGaussianClock_integral_iterated (F : ℝ×ℝ→E)
    (hF : Integrable F criticalGaussianClockMeasure) :
    (∫ p,F p ∂criticalGaussianClockMeasure)=
      ∫ v : ℝ,gaussianParentTimeWeight v•(∫ z : ℝ,gaussianWeight z•F (v,z)) := by
  rw [criticalGaussianClock_integral_eq]
  have hW := (criticalGaussianClock_integrable_iff F).mp hF
  rw [Measure.volume_eq_prod] at hW ⊢
  rw [integral_prod _ hW]
  congr with v
  simp only [mul_smul,integral_smul]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem criticalGaussianPauliClock_integrable_of_slices
    (F : Fin 3×(ℝ×ℝ)→E)
    (hFa : AEStronglyMeasurable F criticalGaussianPauliClockMeasure)
    (hF : ∀ a,Integrable (fun p=>F (a,p)) criticalGaussianClockMeasure) :
    Integrable F criticalGaussianPauliClockMeasure := by
  change Integrable F (Measure.count.prod criticalGaussianClockMeasure)
  apply (integrable_prod_iff hFa).2
  exact ⟨ae_of_all _ hF,Integrable.of_finite⟩

theorem criticalGaussianPauliClock_integral_iterated
    (F : Fin 3×(ℝ×ℝ)→E) (hF : Integrable F criticalGaussianPauliClockMeasure) :
    (∫ p,F p ∂criticalGaussianPauliClockMeasure)=
      ∑ a,∫ v : ℝ,gaussianParentTimeWeight v•
        (∫ z : ℝ,gaussianWeight z•F (a,v,z)) := by
  change Integrable F (Measure.count.prod criticalGaussianClockMeasure) at hF
  have hSlice := ((integrable_prod_iff hF.aestronglyMeasurable).mp hF).1
  rw [Measure.ae_count_iff] at hSlice
  rw [criticalGaussianPauliClockMeasure,integral_prod _ hF,integral_count]
  exact Finset.sum_congr rfl fun a _=>criticalGaussianClock_integral_iterated _ (hSlice a)

end TFIMCKG
