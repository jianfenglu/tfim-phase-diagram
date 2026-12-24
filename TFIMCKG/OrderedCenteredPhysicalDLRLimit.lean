module
public import TFIMCKG.OrderedCenteredActualFiniteDLR
public import TFIMCKG.OrderedThermodynamicCylinderDLR
public import Mathlib.MeasureTheory.Constructions.Cylinders

/-! No finite DLR registration remains in the centered-box limit.
Only convergence of the two ordinary local cylinder-weighted
expectations, integrability, and exterior measurability are used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal Topology

def orderedCenteredOutsideSigma (r : ℕ) : MeasurableSpace OrderedGlobalRationalPath :=
  MeasurableSpace.comap (orderedCenteredOutsideRational r) inferInstance

theorem orderedCenteredOutsideSigma_le (r : ℕ) :
    orderedCenteredOutsideSigma r≤(inferInstance : MeasurableSpace OrderedGlobalRationalPath) :=
  (Measurable.of_eval (fun _=>measurable_pi_apply _)).comap_le

def orderedCenteredExteriorCylinders (r : ℕ) : Set (Set OrderedGlobalRationalPath) :=
  (fun D=>orderedCenteredOutsideRational r ⁻¹' D) ''
    measurableCylinders (fun _ : OrderedCenteredOutsideGlobal r×OrderedWorldlineRationalTime=>Bool)

theorem orderedCenteredExteriorCylinders_generates (r : ℕ) :
    orderedCenteredOutsideSigma r=MeasurableSpace.generateFrom (orderedCenteredExteriorCylinders r) := by
  unfold orderedCenteredOutsideSigma orderedCenteredExteriorCylinders
  rw [← MeasurableSpace.comap_generateFrom,generateFrom_measurableCylinders]

theorem orderedCenteredExteriorCylinders_pi (r : ℕ) : IsPiSystem (orderedCenteredExteriorCylinders r) := by
  rintro _ ⟨C,hC,rfl⟩ _ ⟨D,hD,rfl⟩ _
  exact ⟨C∩D,inter_mem_measurableCylinders hC hD,Set.preimage_inter.symm⟩

theorem orderedCenteredExteriorCylinders_univ (r : ℕ) :
    Set.univ∈orderedCenteredExteriorCylinders r :=
  ⟨Set.univ,univ_mem_measurableCylinders _,Set.preimage_univ⟩

/-- A genuine local path convergence result for the displayed
ordinary finite family is enough for the limiting conditional identity.
There is no asserted infinite thermodynamic existence here. -/
theorem orderedCenteredWorldline_condExp_of_localCylinders
    (r : ℕ) (wall : OrderedBoxWall) (g : ℝ≥0) (K : ℝ) (pad : Bool)
    [∀ N : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+N+1))]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (T : OrderedRationalRodArray (Site (2*r+1))→ℝ) (hT : Measurable T)
    (C : ℝ) (hC : 0≤C) (hBound : ∀ w,|T w|≤C) :
    let F := T ∘ orderedCenteredInnerRational r
    let Q := orderedCenteredKernelOnGlobal r g K T
    let μs := fun n => orderedCenteredFiniteGibbs (r:=r) (R:=r+n+1) (by omega) wall g K pad
    Integrable F μ → Integrable Q μ → AEStronglyMeasurable[orderedCenteredOutsideSigma r] Q μ →
    (∀ A∈orderedCenteredExteriorCylinders r,
      Tendsto (fun n=>∫w in A,F w ∂μs n) atTop (𝓝 (∫w in A,F w ∂μ))) →
    (∀ A∈orderedCenteredExteriorCylinders r,
      Tendsto (fun n=>∫w in A,Q w ∂μs n) atTop (𝓝 (∫w in A,Q w ∂μ))) →
    MeasureTheory.condExp (m₀:=(inferInstance : MeasurableSpace OrderedGlobalRationalPath))
      (orderedCenteredOutsideSigma r) μ F =ᵐ[μ] Q := by
  dsimp only
  intro hF hQ hQm hLimF hLimQ
  apply orderedCylinderLimit_condExp _ μ (orderedCenteredOutsideSigma r) (orderedCenteredOutsideSigma_le r)
    (orderedCenteredExteriorCylinders r) (orderedCenteredExteriorCylinders_generates r)
    (orderedCenteredExteriorCylinders_pi r) (orderedCenteredExteriorCylinders_univ r)
    _ _ hF hQ hQm _ hLimF hLimQ
  rintro A ⟨D,hD,rfl⟩
  exact Eventually.of_forall (fun n=>orderedCenteredActualFiniteDLR_cylinder
    (r:=r) (R:=r+n+1) (by omega) wall g K pad T hT C hC hBound D
    (MeasurableSet.of_mem_measurableCylinders hD))

end TFIMCKG
