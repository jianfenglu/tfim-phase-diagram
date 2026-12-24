module

public import TFIMCKG.NewResults.Rods.Complex

/-!
# Exterior predictors for the rod Poincaré inequality

Appendix L.2.7, pp. 160–161, L5877–L5880. The mean squared error of any
predictor depending only on the other rods bounds the corresponding
conditional variance. In particular, one may use the conditional mean
given the other endpoint pairs.
-/

public section

namespace TFIMCKG

open MeasureTheory ProbabilityTheory

private theorem integral_condVar_le_integral_sq_sub {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {f u : Ω → ℝ}
    (hm : m ≤ m₀) (hf : MemLp f 2 μ) (hu : MemLp u 2 μ) (huₘ : Measurable[m] u) :
    (∫ ω, condVar m f μ ω ∂μ) ≤ ∫ ω, (f ω - u ω) ^ 2 ∂μ := by
  have hsub := condExp_sub (hf.integrable one_le_two) (hu.integrable one_le_two) m
  rw [condExp_of_stronglyMeasurable hm huₘ.stronglyMeasurable (hu.integrable one_le_two)] at hsub
  have hshift : condVar m f μ =ᵐ[μ] condVar m (f - u) μ := by
    unfold condVar
    apply condExp_congr_ae
    filter_upwards [hsub] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply, hω, sub_sub_sub_cancel_right]
  rw [integral_congr_ae hshift]
  exact (integral_mono_ae integrable_condVar integrable_condExp
    (condVar_ae_le_condExp_sq hm (hf.sub hu))).trans_eq (integral_condExp hm)

/-- A bounded complex test can be compared to a different bounded exterior
predictor at each site, with no change in the rate-one rod gap. -/
theorem rodHeatBathGap_complex_le_sum_sq
    (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L) (hg : 0 < g)
    (f : OrderedUnitRodArray (Site L) → ℂ) (hf : Measurable f)
    (hb : ∃ B : ℝ, ∀ ω, ‖f ω‖ ≤ B)
    (u : Site L → OrderedUnitRodArray (Site L) → ℂ)
    (hu : ∀ x, Measurable[rodExterior x] (u x))
    (hub : ∀ x, ∃ B : ℝ, ∀ ω, ‖u x ω‖ ≤ B) :
    let μ := rodMeasure L b K ⟨g, hg.le⟩
    rodHeatBathGap L b K g hL hg * ((∫ ω, ‖f ω‖ ^ 2 ∂μ) - ‖∫ ω, f ω ∂μ‖ ^ 2) ≤
      ∑ x : Site L, ∫ ω, ‖f ω - u x ω‖ ^ 2 ∂μ := by
  let μ := rodMeasure L b K ⟨g, hg.le⟩
  let _ : IsProbabilityMeasure μ := (rodHeatBathGap_characterization L b K g hL hg).1
  refine (rodHeatBathGap_complex L b K g hL hg f hf hb).trans ?_
  obtain ⟨B, hB⟩ := hb
  have hf₂ : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all μ hB)
  refine Finset.sum_le_sum fun x _ => ?_
  obtain ⟨C, hC⟩ := hub x
  have hm := rodExterior_le x
  have hu₂ : MemLp (u x) 2 μ :=
    MemLp.of_bound ((hu x).mono hm le_rfl).aestronglyMeasurable C (ae_of_all μ hC)
  have hsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp_rw [hsq, Complex.sub_re, Complex.sub_im]
  exact (add_le_add
    (integral_condVar_le_integral_sq_sub hm hf₂.re hu₂.re
      (Complex.continuous_re.measurable.comp (hu x)))
    (integral_condVar_le_integral_sq_sub hm hf₂.im hu₂.im
      (Complex.continuous_im.measurable.comp (hu x)))).trans_eq
    (integral_add (hf₂.re.sub hu₂.re).integrable_sq (hf₂.im.sub hu₂.im).integrable_sq).symm

end TFIMCKG
