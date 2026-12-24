module
public import TFIMCKG.OrderedHardRectActualFiniteDLR
public import TFIMCKG.OrderedThermodynamicCylinderDLR
public import Mathlib.MeasureTheory.Constructions.Cylinders

/-! No finite DLR registration remains in the centered-box limit.
Only convergence of the two ordinary local cylinder-weighted
expectations, integrability, and exterior measurability are used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal Topology

def orderedHardRectAmbientRadius (n h i : ℕ) : ℕ := max n (h+1)+i+1

theorem orderedHardRectAmbientFit (n h i : ℕ) :
    OrderedHardRectFits n h (orderedHardRectAmbientRadius n h i) := by
  apply orderedHardRectFits_of_lt
  · have hx := Nat.le_max_left n (h+1)
    unfold orderedHardRectAmbientRadius
    omega
  · have hx := Nat.le_max_right n (h+1)
    unfold orderedHardRectAmbientRadius
    omega

def orderedHardRectOutsideSigma (n h : ℕ) : MeasurableSpace OrderedGlobalRationalPath :=
  MeasurableSpace.comap (orderedHardRectOutsideRational n h) inferInstance

theorem orderedHardRectOutsideSigma_le (n h : ℕ) :
    orderedHardRectOutsideSigma n h≤(inferInstance : MeasurableSpace OrderedGlobalRationalPath) :=
  (Measurable.of_eval (fun _=>measurable_pi_apply _)).comap_le

def orderedHardRectExteriorCylinders (n h : ℕ) : Set (Set OrderedGlobalRationalPath) :=
  (fun D=>orderedHardRectOutsideRational n h ⁻¹' D) ''
    measurableCylinders (fun _ : OrderedHardRectOutsideGlobal n h×OrderedWorldlineRationalTime=>Bool)

theorem orderedHardRectExteriorCylinders_generates (n h : ℕ) :
    orderedHardRectOutsideSigma n h=MeasurableSpace.generateFrom (orderedHardRectExteriorCylinders n h) := by
  unfold orderedHardRectOutsideSigma orderedHardRectExteriorCylinders
  rw [← MeasurableSpace.comap_generateFrom,generateFrom_measurableCylinders]

theorem orderedHardRectExteriorCylinders_pi (n h : ℕ) : IsPiSystem (orderedHardRectExteriorCylinders n h) := by
  rintro _ ⟨C,hC,rfl⟩ _ ⟨D,hD,rfl⟩ _
  exact ⟨C∩D,inter_mem_measurableCylinders hC hD,Set.preimage_inter.symm⟩

theorem orderedHardRectExteriorCylinders_univ (n h : ℕ) :
    Set.univ∈orderedHardRectExteriorCylinders n h :=
  ⟨Set.univ,univ_mem_measurableCylinders _,Set.preimage_univ⟩

/-- A genuine local path convergence result for the displayed
ordinary finite family is enough for the limiting conditional identity.
There is no asserted infinite thermodynamic existence here. -/
theorem orderedHardRectWorldline_condExp_of_localCylinders
    (n h : ℕ) (wall : OrderedBoxWall) (g : ℝ≥0) (K : ℝ) (pad : Bool)
    [∀ N : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h N))]
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (T : OrderedRationalRodArray (OrderedRectSite n h)→ℝ) (hT : Measurable T)
    (C : ℝ) (hC : 0≤C) (hBound : ∀ w,|T w|≤C) :
    let F := T ∘ orderedHardRectInnerRational n h
    let Q := orderedHardRectKernelOnGlobal n h g K T
    let μs := fun i => orderedHardRectFiniteGibbs (orderedHardRectAmbientFit n h i) wall g K pad
    Integrable F μ → Integrable Q μ → AEStronglyMeasurable[orderedHardRectOutsideSigma n h] Q μ →
    (∀ A∈orderedHardRectExteriorCylinders n h,
      Tendsto (fun n=>∫w in A,F w ∂μs n) atTop (𝓝 (∫w in A,F w ∂μ))) →
    (∀ A∈orderedHardRectExteriorCylinders n h,
      Tendsto (fun n=>∫w in A,Q w ∂μs n) atTop (𝓝 (∫w in A,Q w ∂μ))) →
    MeasureTheory.condExp (m₀:=(inferInstance : MeasurableSpace OrderedGlobalRationalPath))
      (orderedHardRectOutsideSigma n h) μ F =ᵐ[μ] Q := by
  dsimp only
  intro hF hQ hQm hLimF hLimQ
  apply orderedCylinderLimit_condExp _ μ (orderedHardRectOutsideSigma n h) (orderedHardRectOutsideSigma_le n h)
    (orderedHardRectExteriorCylinders n h) (orderedHardRectExteriorCylinders_generates n h)
    (orderedHardRectExteriorCylinders_pi n h) (orderedHardRectExteriorCylinders_univ n h)
    _ _ hF hQ hQm _ hLimF hLimQ
  rintro A ⟨D,hD,rfl⟩
  exact Eventually.of_forall (fun i=>orderedHardRectActualFiniteDLR_cylinder
    (orderedHardRectAmbientFit n h i) wall g K pad T hT C hC hBound D
    (MeasurableSet.of_mem_measurableCylinders hD))

end TFIMCKG
