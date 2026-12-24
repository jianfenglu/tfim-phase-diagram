module
public import TFIMCKG.OrderedPhysicalFiniteApproxObservables
public import TFIMCKG.OrderedHardRectSpinLocalLimits

/-! The lower-u hard rectangle requires only a finite-coordinate
spin and the same verified normalized signed kernel approximation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal BigOperators Topology

variable {Ω : Type} [MeasurableSpace Ω]

theorem orderedHardRectExteriorCylinder_finite_indicator (n h : ℕ) (B : Set OrderedGlobalRationalPath)
    (hB : B∈orderedHardRectExteriorCylinders n h) :
    MeasurableSet B ∧ OrderedFiniteRationalObservable (B.indicator (1 : OrderedGlobalRationalPath→ℝ)) := by
  obtain ⟨D,hD,rfl⟩ := hB
  have hm : Measurable (orderedHardRectOutsideRational n h) :=
    Measurable.of_eval (fun _=>measurable_pi_apply _)
  refine ⟨hm (MeasurableSet.of_mem_measurableCylinders hD),?_⟩
  exact orderedFiniteExteriorIndicator_pullback
    (fun z : OrderedHardRectOutsideGlobal n h × OrderedWorldlineRationalTime=>(z.1.val,z.2)) D hD

def orderedHardRectSpinCylinderConvergence_of_multitime
    (n h : ℕ) (g : ℝ≥0) (K : ℝ)
    [∀ i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hRead : Measurable (fun w=>orderedWorldlineRationalRead (P w)))
    (hSupport : orderedPhysicalWorldlineSupport μ P)
    (hConv : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g K true)
      (μ.map (fun w=>orderedWorldlineRationalRead (P w)))) :
    OrderedHardRectSpinCylinderConvergence n h g K
      (μ.map (fun w=>orderedWorldlineRationalRead (P w))) := by
  let T (x : OrderedRectSite n h) := orderedHardRectRationalSpin x
  let F (x : OrderedRectSite n h) := T x∘orderedHardRectInnerRational n h
  let Q (x : OrderedRectSite n h) := orderedHardRectKernelOnGlobal n h g K (T x)
  let A (x : OrderedRectSite n h) : OrderedAmbientRodApproximation (Empty.elim : Empty→ℤ×ℤ) (F x) :=
    orderedAmbientFiniteRodApproximation (F x)
      (orderedFiniteRationalObservable_of_queries
        (fun _ : Unit=>(orderedHardRectInnerPhysical x,orderedWorldlineZeroRational)) (fun q=>spin (q ())))
      1 (fun X=>orderedHardRectRationalSpin_abs_le x (orderedHardRectInnerRational n h X))
  let B (x : OrderedRectSite n h) : OrderedAmbientRodApproximation (orderedHardPinRectOuter n h) (Q x) :=
    orderedAmbientKernelRodApproximation (orderedHardPinRectOuter n h) g
      (orderedRectBondSrc (n:=n) (h:=h)) orderedRectBondDst (orderedHardPinRectCollarSite n h) K (T x)
      (orderedHardRectRationalSpin_measurable x) 1 (by norm_num) (orderedHardRectRationalSpin_abs_le x)
  have hL {J : Type} [Fintype J] (w : J→ℤ×ℤ) (G : OrderedGlobalRationalPath→ℝ)
      (H : OrderedAmbientRodApproximation w G) (D : Set OrderedGlobalRationalPath)
      (hD : D∈orderedHardRectExteriorCylinders n h) :
      Tendsto (fun i=>∫X in D,G X ∂orderedHardRectFiniteGibbs (orderedHardRectAmbientFit n h i)
        (.pin true) g K true) atTop
        (𝓝 (∫X in D,G X ∂μ.map (fun w=>orderedWorldlineRationalRead (P w)))) := by
    obtain ⟨hm,hf⟩ := orderedHardRectExteriorCylinder_finite_indicator n h D hD
    have hc := orderedAmbientRodApprox_weighted_limit w G H (.pin true) true g K
      μ P hRead hSupport hConv D hm hf
    have hR : Tendsto (orderedHardRectAmbientRadius n h) atTop atTop :=
      orderedAmbientRadius_add_tendsto (max n (h+1))
    exact (hc.comp hR).congr' (Eventually.of_forall (fun i=>by
      change (∫X in D,G X ∂orderedAmbientRationalGibbs (orderedHardRectAmbientRadius n h i)
        (.pin true) g K true)=
        (∫X in D,G X ∂orderedHardRectFiniteGibbs (orderedHardRectAmbientFit n h i) (.pin true) g K true)
      rw [orderedHardRectFiniteGibbs_eq_ambient (orderedHardRectAmbientFit n h i)]))
  exact ⟨fun x=>orderedAmbientRodApprox_integrable _ (F x) (A x) μ P hRead hSupport,
    fun x=>orderedAmbientRodApprox_integrable _ (Q x) (B x) μ P hRead hSupport,
    fun x D hD=>hL _ (F x) (A x) D hD,fun x D hD=>hL _ (Q x) (B x) D hD⟩

end TFIMCKG
