module
public import TFIMCKG.OrderedThermodynamicCylinderDLR
public import Mathlib.Topology.Algebra.Indicator

/-! A precise weak-convergence variant: use a common registered local
path topology such that the generating exterior cylinder indicators
and the two tested local functionals are continuous. A plain assertion
of convergence of individual spin correlations is not sufficient. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] [TopologicalSpace Ω]

def OrderedLocalBoundedContinuousConvergence (μs : ℕ→Measure Ω) (μ : Measure Ω) : Prop :=
  ∀ f : Ω→ℝ, Measurable f → Continuous f → (∃ B : ℝ, 0≤B ∧ ∀ w,|f w|≤B) →
    Tendsto (fun n=>∫w,f w ∂μs n) atTop (𝓝 (∫w,f w ∂μ))

theorem orderedCylinderLimit_condExp_of_localWeak
    (μs : ℕ→Measure Ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    (outside : MeasurableSpace Ω) (hSub : outside≤m₀)
    (C : Set (Set Ω)) (hC : outside=MeasurableSpace.generateFrom C)
    (hPi : IsPiSystem C) (hUniv : Set.univ∈C) (hClopen : ∀ A∈C,IsClopen A)
    (F Q : Ω→ℝ) (hF : @Measurable Ω ℝ m₀ _ F) (hFc : Continuous F)
    (hQ : AEStronglyMeasurable[outside] Q μ) (hQglob : @Measurable Ω ℝ m₀ _ Q) (hQc : Continuous Q)
    (B D : ℝ) (hB : 0≤B) (hD : 0≤D) (hBF : ∀ w,|F w|≤B) (hDQ : ∀ w,|Q w|≤D)
    (hFin : ∀ A∈C,∀ᶠ n in atTop,(∫w in A,Q w ∂μs n)=(∫w in A,F w ∂μs n))
    (hWeak : OrderedLocalBoundedContinuousConvergence (m₀:=m₀) μs μ) :
    MeasureTheory.condExp (m₀:=m₀) outside μ F =ᵐ[μ] Q := by
  have hi {f : Ω→ℝ} (hf : @Measurable Ω ℝ m₀ _ f) (B : ℝ) (hb : ∀ w,|f w|≤B) : Integrable f μ :=
    (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ (fun w=>by simpa [Real.norm_eq_abs] using hb w))
  have hlim (f : Ω→ℝ) (hf : @Measurable Ω ℝ m₀ _ f) (hc : Continuous f) (B : ℝ) (hB : 0≤B) (hb : ∀ w,|f w|≤B)
      (A : Set Ω) (hA : A∈C) :
      Tendsto (fun n=>∫w in A,f w ∂μs n) atTop (𝓝 (∫w in A,f w ∂μ)) := by
    have hm' : MeasurableSet[outside] A := by
      rw [hC]
      exact .basic A hA
    have hm : @MeasurableSet Ω m₀ A := hSub A hm'
    have hBound (w : Ω) : |A.indicator f w|≤B := by
      by_cases hw : w∈A
      · simpa [Set.indicator_of_mem hw] using hb w
      · simpa [Set.indicator_of_notMem hw] using hB
    have h := hWeak (A.indicator f) (hf.indicator hm) ((hClopen A hA).continuous_indicator hc)
      ⟨B,hB,hBound⟩
    simpa only [integral_indicator hm] using h
  exact orderedCylinderLimit_condExp (m₀:=m₀) μs μ outside hSub C hC hPi hUniv F Q (hi hF B hBF)
    (hi hQglob D hDQ) hQ hFin (hlim F hF hFc B hB hBF) (hlim Q hQglob hQc D hD hDQ)

end TFIMCKG
