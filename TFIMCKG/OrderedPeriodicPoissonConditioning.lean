module
public import TFIMCKG.OrderedPeriodicPoissonCommonPath
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Thin kernel for the genuine continuum registration. The only input
is the unconditioned marked-Poisson mass of the joint event: prescribed
mesh readout AND every rod has even total count. Its normalizer follows
by summing that disjoint finite partition, rather than by assumption. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators NNReal ENNReal

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]

/-- Explicit normalized law for the restriction to a physical closure
event, from its unconditioned closed-readout cylinder masses. -/
theorem orderedPoisson_cycleRegistration_of_rawCylinders
    (ν : Measure Ω) [IsFiniteMeasure ν] (C : Set Ω) (hC : MeasurableSet C)
    (path : Ω→V→ℝ→Bool) (g : ℝ≥0)
    (hRead : ∀ M, Measurable (orderedWorldlineRead path M))
    (hRaw : ∀ M (a : SpinConfig (GraphFKVertex V M)),
      ν.real (orderedWorldlineRead path M ⁻¹' {a} ∩ C) =
        orderedPeriodicPoissonCylinderMass M (g/((M:ℝ≥0)+1)) a) :
    OrderedPeriodicPoissonCycleRegistration (ProbabilityTheory.cond ν C) path g := by
  intro M F
  let T := orderedWorldlineRead path M
  let L := orderedPeriodicPoissonCylinderMass (V := V) M (g/((M:ℝ≥0)+1))
  let νT := (ν.restrict C).map T
  have hT : Measurable T := hRead M
  let _ : IsFiniteMeasure νT := Measure.isFiniteMeasure_map (ν.restrict C) T
  have hL (a : SpinConfig (GraphFKVertex V M)) : νT.real {a}=L a := by
    unfold νT
    rw [measureReal_def,Measure.map_apply hT (measurableSet_singleton a),← measureReal_def,
      measureReal_restrict_apply (hT (measurableSet_singleton a))]
    exact hRaw M a
  have hIntegr (f : SpinConfig (GraphFKVertex V M)→ℝ) :
      (∫ω, f (T ω) ∂ν.restrict C) = ∑ a,L a*f a := by
    rw [← integral_map hT.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    apply Finset.sum_congr rfl
    intro a _
    change νT.real {a} • f a = L a*f a
    rw [hL,smul_eq_mul]
  have hDen : ν.real C=∑ a,L a := by
    simpa [integral_const,measureReal_restrict_apply_univ] using hIntegr (fun _=>1)
  unfold ProbabilityTheory.cond disorderedLawMean disorderedSpinNormalized
  change (∫ω, F (T ω) ∂((ν C)⁻¹ • ν.restrict C)) = ∑ a,L a/(∑ b,L b)*F a
  rw [integral_smul_measure,ENNReal.toReal_inv,← measureReal_def,hDen,hIntegr]
  simp_rw [smul_eq_mul,div_mul_eq_mul_div,←Finset.sum_div]
  ring

end TFIMCKG
