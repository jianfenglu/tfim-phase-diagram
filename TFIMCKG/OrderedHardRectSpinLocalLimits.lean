module
public import TFIMCKG.OrderedHardRectRealSignedDLR

/-! The lower-coupling one-point hard-rectangle signed specification
is supplied by the same physical local-cylinder passage. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal Topology

variable {Ω : Type} [m₀ : MeasurableSpace Ω]

def orderedHardRectRationalSpin {n h : ℕ} (x : OrderedRectSite n h)
    (X : OrderedRationalRodArray (OrderedRectSite n h)) : ℝ :=
  spin (X (x,orderedWorldlineZeroRational))

theorem orderedHardRectRationalSpin_measurable {n h : ℕ} (x : OrderedRectSite n h) :
    Measurable (orderedHardRectRationalSpin x) :=
  (measurable_of_countable spin).comp (measurable_pi_apply _)

theorem orderedHardRectRationalSpin_abs_le {n h : ℕ} (x : OrderedRectSite n h)
    (X : OrderedRationalRodArray (OrderedRectSite n h)) :
    |orderedHardRectRationalSpin x X|≤1 := by
  unfold orderedHardRectRationalSpin
  cases X (x,orderedWorldlineZeroRational) <;> norm_num [spin]

structure OrderedHardRectSpinCylinderConvergence (n h : ℕ) (g : ℝ≥0) (K : ℝ)
    (ν : Measure OrderedGlobalRationalPath)
    [∀ i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))] where
  F_integrable : ∀ x : OrderedRectSite n h, Integrable
    (orderedHardRectRationalSpin x∘orderedHardRectInnerRational n h) ν
  Q_integrable : ∀ x : OrderedRectSite n h, Integrable
    (orderedHardRectKernelOnGlobal n h g K (orderedHardRectRationalSpin x)) ν
  F_limit : ∀ (x : OrderedRectSite n h) A, A∈orderedHardRectExteriorCylinders n h →
    let F := orderedHardRectRationalSpin x∘orderedHardRectInnerRational n h
    Tendsto (fun i=>∫w in A,F w ∂orderedHardRectFiniteGibbs (orderedHardRectAmbientFit n h i)
      (.pin true) g K true) atTop (𝓝 (∫w in A,F w ∂ν))
  Q_limit : ∀ (x : OrderedRectSite n h) A, A∈orderedHardRectExteriorCylinders n h →
    let Q := orderedHardRectKernelOnGlobal n h g K (orderedHardRectRationalSpin x)
    Tendsto (fun i=>∫w in A,Q w ∂orderedHardRectFiniteGibbs (orderedHardRectAmbientFit n h i)
      (.pin true) g K true) atTop (𝓝 (∫w in A,Q w ∂ν))

theorem orderedHardRectSpinSignedDLR_of_localLimits (n h : ℕ) (g : ℝ≥0) (K : ℝ)
    [∀ i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hmeas : ∀ x (s : OrderedUnitWorldlineTime), Measurable (fun w=>P w x s.val))
    (hLeft : ∀ᵐ w ∂μ,∀ x,OrderedWorldlineLeftRegular (P w x))
    (hSupport : orderedPhysicalWorldlineSupport μ P)
    (conv : OrderedHardRectSpinCylinderConvergence n h g K
      (μ.map (fun w=>orderedWorldlineRationalRead (P w))))
    (x : OrderedRectSite n h) :
    OrderedNearestNeighborWorldlineDLR (m₀:=m₀) μ (orderedHardRectRealOutside n h P)
      (orderedUniformPoissonWorldline (OrderedRectSite n h) g)
      orderedPoissonWorldlinePath orderedRectBondSrc orderedRectBondDst
      (orderedHardPinRectCollarSite n h) K (fun w j s=>P w (orderedHardPinRectOuter n h j) s)
      (orderedPhysicalSpatialSpin P (orderedRectPinPhysicalSite n (h+1)
        (orderedPinRectVertices n h (.inl x))))
      (fun a=>spin (orderedPoissonWorldlinePath a x 0)) := by
  let R : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
  let T := orderedHardRectRationalSpin x
  have hT : Measurable T := orderedHardRectRationalSpin_measurable x
  let _ : IsFiniteMeasure (μ.map R) := Measure.isFiniteMeasure_map μ R
  have hQ := (orderedHardRectKernelOnGlobal_outside_measurable n h g K T hT).stronglyMeasurable.aestronglyMeasurable
    (μ:=μ.map R)
  have hRat := orderedHardRectWorldline_condExp_of_localCylinders n h (.pin true) g K true
    (μ.map R) T hT 1 (by norm_num) (orderedHardRectRationalSpin_abs_le x)
    (conv.F_integrable x) (conv.Q_integrable x) hQ (conv.F_limit x) (conv.Q_limit x)
  have hCollar : ∀ᵐ w ∂μ,∀ j : OrderedHardPinRectCollar n h,
      OrderedFiniteJump (fun s=>spin (P w (orderedHardPinRectOuter n h j) s)) :=
    eventually_all.mpr (fun j=>hSupport (orderedHardPinRectOuter n h j))
  have hc := orderedHardRectRealSignedDLR_of_rational n h g K μ P hmeas hLeft hCollar T hT
    (conv.F_integrable x) (conv.Q_integrable x) hRat
  have hzero : (orderedWorldlineZeroRational.val:ℝ) = 0 := by simp [orderedWorldlineZeroRational]
  unfold orderedPhysicalSpatialSpin
  simpa only [T,orderedHardRectRationalSpin,orderedWorldlineRationalRead,
    hzero,orderedPhysicalSpatialSpin,
    orderedHardRectInnerPhysical_pinVertex] using hc

def orderedRectActualSignedDLRSpec_of_localLimits (g : ℝ≥0) (K : ℝ)
    [∀ n h i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hmeas : ∀ x (s : OrderedUnitWorldlineTime), Measurable (fun w=>P w x s.val))
    (hLeft : ∀ᵐ w ∂μ,∀ x,OrderedWorldlineLeftRegular (P w x))
    (hSupport : orderedPhysicalWorldlineSupport μ P)
    (hConv : ∀ n h, OrderedHardRectSpinCylinderConvergence n h g K
      (μ.map (fun w=>orderedWorldlineRationalRead (P w)))) :
    OrderedRectActualSignedDLRSpec μ P K g where
  outside n h := orderedHardRectRealOutside n (h-1) P
  sub := by
    intro n h
    apply Measurable.comap_le
    exact Measurable.of_eval (fun z=>hmeas z.1.val z.2)
  supported := hSupport
  signed := by
    intro n h x
    simpa only [Nat.add_sub_cancel] using
      orderedHardRectSpinSignedDLR_of_localLimits n h g K μ P hmeas hLeft hSupport
        (hConv n h) x

end TFIMCKG
