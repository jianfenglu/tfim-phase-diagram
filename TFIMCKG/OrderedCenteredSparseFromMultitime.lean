module
public import TFIMCKG.OrderedPhysicalFiniteApproxObservables
public import TFIMCKG.OrderedCenteredSparseLocalLimits

/-! Both weighted sparse DLR limits now follow from *ordinary*
multitime convergence of the common physical ambient boxes. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal BigOperators Topology

variable {Ω : Type} [MeasurableSpace Ω]

theorem orderedCenteredExteriorCylinder_finite_indicator (r : ℕ) (B : Set OrderedGlobalRationalPath)
    (hB : B∈orderedCenteredExteriorCylinders r) :
    MeasurableSet B ∧ OrderedFiniteRationalObservable (B.indicator (1 : OrderedGlobalRationalPath→ℝ)) := by
  obtain ⟨D,hD,rfl⟩ := hB
  have hm : Measurable (orderedCenteredOutsideRational r) :=
    Measurable.of_eval (fun _=>measurable_pi_apply _)
  refine ⟨hm (MeasurableSet.of_mem_measurableCylinders hD),?_⟩
  exact orderedFiniteExteriorIndicator_pullback
    (fun z : OrderedCenteredOutsideGlobal r × OrderedWorldlineRationalTime=>(z.1.val,z.2)) D hD

def orderedCenteredSparseCylinderConvergence_of_multitime
    (r : ℕ) (upper : Bool) (g : ℝ≥0) (K t : ℝ) (k : ℕ) (pos : Fin k→ℕ)
    [∀ i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hRead : Measurable (fun w=>orderedWorldlineRationalRead (P w)))
    (hSupport : orderedPhysicalWorldlineSupport μ P)
    (hConv : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin upper) g K upper)
      (μ.map (fun w=>orderedWorldlineRationalRead (P w)))) :
    OrderedCenteredSparseCylinderConvergence r upper g K t k pos
      (μ.map (fun w=>orderedWorldlineRationalRead (P w))) := by
  let loc := orderedSparseBoxPosition r∘pos
  let loc' := orderedCenteredPhysicalSite r∘loc
  let T := orderedRationalSparseTilt k loc t
  let F := T∘orderedCenteredInnerRational r
  let Q := orderedCenteredKernelOnGlobal r g K T
  let A : OrderedAmbientRodApproximation loc' F :=
    orderedAmbientSparseRodApproximation t k loc'
  let B : OrderedAmbientRodApproximation (orderedSparseCenteredExterior r) Q :=
    orderedAmbientKernelRodApproximation (orderedSparseCenteredExterior r) g
      (orderedRectBondSrc (n:=2*r) (h:=2*r)) orderedRectBondDst (criticalExitInner r) K T
      (orderedRationalSparseTilt_measurable k loc t) (Real.exp (|t| *(k:ℝ))) (Real.exp_pos _).le
      (orderedRationalSparseTilt_bound k loc t)
  have hL {J : Type} [Fintype J] (w : J→ℤ×ℤ) (G : OrderedGlobalRationalPath→ℝ)
      (H : OrderedAmbientRodApproximation w G) (D : Set OrderedGlobalRationalPath)
      (hD : D∈orderedCenteredExteriorCylinders r) :
      Tendsto (fun i=>∫X in D,G X ∂orderedCenteredFiniteGibbs (r:=r) (R:=r+i+1)
        (by omega) (.pin upper) g K upper) atTop
        (𝓝 (∫X in D,G X ∂μ.map (fun w=>orderedWorldlineRationalRead (P w)))) := by
    obtain ⟨hm,hf⟩ := orderedCenteredExteriorCylinder_finite_indicator r D hD
    have hc := orderedAmbientRodApprox_weighted_limit w G H (.pin upper) upper g K
      μ P hRead hSupport hConv D hm hf
    exact (hc.comp (orderedAmbientRadius_add_tendsto r)).congr' (Eventually.of_forall (fun i=>by
      change (∫X in D,G X ∂orderedAmbientRationalGibbs (r+i+1) (.pin upper) g K upper)=
        (∫X in D,G X ∂orderedCenteredFiniteGibbs (r:=r) (R:=r+i+1) (by omega) (.pin upper) g K upper)
      rw [orderedCenteredFiniteGibbs_eq_ambient (r:=r) (R:=r+i+1) (by omega)]))
  exact ⟨orderedAmbientRodApprox_integrable loc' F A μ P hRead hSupport,
    orderedAmbientRodApprox_integrable _ Q B μ P hRead hSupport,
    fun D hD=>hL loc' F A D hD,fun D hD=>hL _ Q B D hD⟩

end TFIMCKG
