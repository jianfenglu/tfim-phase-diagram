module
public import TFIMCKG.OrderedCenteredSparseFromReal

/-! The same centered-square local-cylinder theorem yields the actual
signed sparse specification under either fixed outer sign. Ordinary
local convergence is an explicit input, not a conditional Gibbs
identity or a domination premise. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal Topology BigOperators Interval

variable {Ω : Type} [m₀ : MeasurableSpace Ω]

structure OrderedCenteredSparseCylinderConvergence
    (r : ℕ) (upper : Bool) (g : ℝ≥0) (K t : ℝ) (k : ℕ) (pos : Fin k→ℕ)
    (ν : Measure OrderedGlobalRationalPath)
    [∀ i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))] where
  F_integrable : Integrable
    (orderedRationalSparseTilt k (orderedSparseBoxPosition r ∘ pos) t∘orderedCenteredInnerRational r) ν
  Q_integrable : Integrable
    (orderedCenteredKernelOnGlobal r g K (orderedRationalSparseTilt k (orderedSparseBoxPosition r ∘ pos) t)) ν
  F_limit : ∀ A∈orderedCenteredExteriorCylinders r,
    let F := orderedRationalSparseTilt k (orderedSparseBoxPosition r ∘ pos) t∘orderedCenteredInnerRational r
    Tendsto (fun i=>∫w in A,F w ∂orderedCenteredFiniteGibbs (r:=r) (R:=r+i+1)
      (by omega) (.pin upper) g K upper) atTop (𝓝 (∫w in A,F w ∂ν))
  Q_limit : ∀ A∈orderedCenteredExteriorCylinders r,
    let Q := orderedCenteredKernelOnGlobal r g K (orderedRationalSparseTilt k (orderedSparseBoxPosition r ∘ pos) t)
    Tendsto (fun i=>∫w in A,Q w ∂orderedCenteredFiniteGibbs (r:=r) (R:=r+i+1)
      (by omega) (.pin upper) g K upper) atTop (𝓝 (∫w in A,Q w ∂ν))

theorem orderedCenteredSparseSignedDLR_of_localLimits
    (r : ℕ) (upper : Bool) (g : ℝ≥0) (K t : ℝ) (k : ℕ) (pos : Fin k→ℕ)
    (hFit : ∀ j,pos j≤r)
    [∀ i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hmeas : ∀ x (s : OrderedUnitWorldlineTime), Measurable (fun w=>P w x s.val))
    (hLeft : ∀ᵐ w ∂μ,∀ x,OrderedWorldlineLeftRegular (P w x))
    (hSupport : orderedPhysicalWorldlineSupport μ P)
    (conv : OrderedCenteredSparseCylinderConvergence r upper g K t k pos
      (μ.map (fun w=>orderedWorldlineRationalRead (P w)))) :
    OrderedNearestNeighborWorldlineDLR (m₀:=m₀) μ (orderedCenteredRealOutside r P)
      (orderedUniformPoissonWorldline (Site (2*r+1)) g)
      orderedPoissonWorldlinePath orderedRectBondSrc orderedRectBondDst
      (criticalExitInner r) K (fun w j s=>P w (orderedSparseCenteredExterior r j) s)
      (orderedSparseColumnTilt (orderedSparsePhysicalColumn P) t k pos)
      (orderedPoissonPhysicalSparseTilt k (orderedSparseBoxPosition r ∘ pos) t) := by
  let R : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
  let T := orderedRationalSparseTilt k (orderedSparseBoxPosition r ∘ pos) t
  have hT : Measurable T := orderedRationalSparseTilt_measurable k _ t
  let _ : IsFiniteMeasure (μ.map R) := Measure.isFiniteMeasure_map μ R
  have hQ := (orderedCenteredKernelOnGlobal_outside_measurable r g K T hT).stronglyMeasurable.aestronglyMeasurable
    (μ:=μ.map R)
  have hRat := orderedCenteredWorldline_condExp_of_localCylinders r (.pin upper) g K upper
    (μ.map R) T hT (Real.exp (|t| *(k:ℝ))) (Real.exp_pos _).le
    (orderedRationalSparseTilt_bound k _ t) conv.F_integrable conv.Q_integrable
    hQ conv.F_limit conv.Q_limit
  exact orderedCenteredSparseSignedDLR_of_rational r g K μ P hmeas hLeft hSupport
    t k pos hFit conv.F_integrable conv.Q_integrable hRat

def orderedSparseActualSignedDLRSpec_of_localLimits
    (upper : Bool) (g : ℝ≥0) (K : ℝ)
    [∀ r i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hmeas : ∀ x (s : OrderedUnitWorldlineTime), Measurable (fun w=>P w x s.val))
    (hLeft : ∀ᵐ w ∂μ,∀ x,OrderedWorldlineLeftRegular (P w x))
    (hSupport : orderedPhysicalWorldlineSupport μ P)
    (hRemote : ∀ r,∀ᶠ j in atTop,
      @Measurable Ω ℝ (orderedCenteredRealOutside r P) _ (orderedSparsePhysicalColumn P j))
    (hStat : ∀ j,Measure.map (orderedSparsePhysicalColumn P j) μ =
      Measure.map (orderedSparsePhysicalColumn P 0) μ)
    (hConv : ∀ t∈Set.Ioc 0 K,∀ k (pos : Fin k→ℕ),∀ᶠ r in atTop,Nonempty
      (OrderedCenteredSparseCylinderConvergence r upper g K t k pos
        (μ.map (fun w=>orderedWorldlineRationalRead (P w))))) :
    OrderedSparseActualSignedDLRSpec μ P K g where
  outside r := orderedCenteredRealOutside r P
  sub := by
    intro r
    apply Measurable.comap_le
    exact Measurable.of_eval (fun z=>hmeas z.1.val z.2)
  remote := hRemote
  stationary := hStat
  supported := hSupport
  signed := by
    intro t ht k pos
    filter_upwards [hConv t ht k pos,orderedSparseCenteredPositions_eventually k pos] with r hr hFit
    exact orderedCenteredSparseSignedDLR_of_localLimits r upper g K t k pos hFit
      μ P hmeas hLeft hSupport hr.some

end TFIMCKG
