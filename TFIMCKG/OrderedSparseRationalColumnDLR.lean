module
public import TFIMCKG.OrderedSparseColumnMeasurableVersion

/-! Conditional estimates use the a.e. representative while the actual
signed Poisson conditional density is evaluated on the original paths. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal ENNReal Topology Interval
variable {Ω : Type} [m₀ : MeasurableSpace Ω]

theorem orderedSparseRealConditionalBounds_of_multitime
    [∀ r i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (upper : Bool) (g : ℝ≥0) (hg : 0<(g:ℝ)) (v : ℝ) (hv : 0≤v)
    (μ : Measure Ω) [IsFiniteMeasure μ] (path : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hEval : ∀ x (s : OrderedUnitWorldlineTime), Measurable (fun w=>path w x s.val))
    (hLeft : ∀ᵐ w ∂μ,∀ x,OrderedWorldlineLeftRegular (path w x))
    (hSupport : orderedPhysicalWorldlineSupport μ path)
    (hConv : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin upper) g v upper)
      (μ.map (fun w=>orderedWorldlineRationalRead (path w))))
    (t : ℝ) (ht : t∈Set.Ioc 0 v) (k : ℕ) (P : Fin k→ℕ) :
    ∀ᶠ R in atTop,∀ᵐ w ∂μ,
      orderedSparseSignedBoxMoment v g t k P false R≤
        μ[orderedSparseColumnTilt (orderedSparsePhysicalColumn path) t k P | orderedCenteredRealOutside R path] w ∧
      μ[orderedSparseColumnTilt (orderedSparsePhysicalColumn path) t k P | orderedCenteredRealOutside R path] w≤
        orderedSparseSignedBoxMoment v g t k P true R := by
  filter_upwards [orderedSparseCenteredPositions_eventually k P] with R hFit
  let A := Site (2*R+1)
  let pos := orderedSparseBoxPosition R ∘ P
  let Ext := fun w e s=>path w (orderedSparseCenteredExterior R e) s
  let r := orderedUniformPoissonRate A g
  let p := orderedUniformPoissonTag A
  have hR := orderedRationalPathReadout_measurable path hEval
  have hD := orderedCenteredSparseSignedDLR_of_localLimits R upper g v t k P hFit
    μ path hEval hLeft hSupport
    (orderedCenteredSparseCylinderConvergence_of_multitime R upper g v t k P μ path hR hSupport hConv)
  have hE : ∀ᵐ w ∂μ,∀ e,OrderedFiniteJump (fun s=>spin (Ext w e s)) :=
    eventually_all.mpr (fun e=>hSupport (orderedSparseCenteredExterior R e))
  have h := orderedActualPoissonSigned_envelopes (m₀:=m₀) μ (orderedCenteredRealOutside R path) g hg
    orderedRectBondSrc orderedRectBondDst (criticalExitInner R) v hv Ext _
    (fun M=>orderedWorldlineMeshSparseTilt M k pos t) _
    (orderedPoissonPhysicalSparseRiemann _ k pos t)
    (fun M=>orderedWorldlineMeshSparseTilt_monotone M k pos t ht.1.le) hE hD
  have hBound (b : Bool) := orderedPoisson_constKernel_sparseMoment r p
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g) hg
    orderedRectBondSrc orderedRectBondDst (criticalExitInner R) v t k pos (criticalBoxCenter R) b
  filter_upwards [h] with w hw
  exact ⟨(hBound false).symm.trans_le hw.1,hw.2.trans_eq (hBound true)⟩

def orderedSparseRationalColumnDLR_of_multitime
    [∀ r i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (upper : Bool) (g : ℝ≥0) (hg : 0<(g:ℝ)) (v : ℝ) (hv : 0≤v)
    (μ : Measure Ω) [IsFiniteMeasure μ] (path : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hEval : ∀ x (s : OrderedUnitWorldlineTime), Measurable (fun w=>path w x s.val))
    (hLeft : ∀ᵐ w ∂μ,∀ x,OrderedWorldlineLeftRegular (path w x))
    (hSupport : orderedPhysicalWorldlineSupport μ path)
    (hStat : ∀ j,Measure.map (orderedSparsePhysicalColumn path j) μ =
      Measure.map (orderedSparsePhysicalColumn path 0) μ)
    (hConv : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin upper) g v upper)
      (μ.map (fun w=>orderedWorldlineRationalRead (path w)))) :
    OrderedSparsePhysicalDLR μ (orderedSparseRationalColumn path) v upper where
  outside r := orderedCenteredRealOutside r path
  sub := by
    intro r
    apply Measurable.comap_le
    exact Measurable.of_eval (fun z=>hEval z.1.val z.2)
  remote := by
    intro r
    filter_upwards [eventually_ge_atTop (r+1)] with j hj
    exact orderedSparseRationalColumn_remote path r j hj
  columnStationary := by
    intro j
    rw [Measure.map_congr (orderedSparseRationalColumn_ae_eq μ path hSupport j),
      Measure.map_congr (orderedSparseRationalColumn_ae_eq μ path hSupport 0)]
    exact hStat j
  envelope := by
    intro t ht k pos
    let z := orderedSparseRationalColumn path
    let F := orderedSparseColumnTilt z t k pos
    have hEq := orderedSparseRationalColumnTilt_ae_eq μ path hSupport t k pos
    have hLim := orderedPureSparseMoment_tendsto_of_multitime upper g hg v t k pos μ path
      (orderedRationalPathReadout_measurable path hEval) hSupport hConv
    rw [← integral_congr_ae hEq] at hLim
    have hB := orderedSparseRealConditionalBounds_of_multitime upper g hg v hv μ path
      hEval hLeft hSupport hConv t ht k pos
    have hT : ∀ᶠ R in atTop,∀ᵐ w ∂μ,
        orderedSparseSignedBoxMoment v g t k pos false R≤ μ[F | orderedCenteredRealOutside R path] w ∧
        μ[F | orderedCenteredRealOutside R path] w≤orderedSparseSignedBoxMoment v g t k pos true R := by
      filter_upwards [hB] with R hr
      have hcond := MeasureTheory.condExp_congr_ae (m:=orderedCenteredRealOutside R path) hEq
      filter_upwards [hr,hcond] with w hw he
      rw [he]
      exact hw
    cases upper
    · have hS : orderedSparseSignedTest z t k pos false = -F := by
        funext w
        simp [orderedSparseSignedTest,F]
      rw [hS]
      refine ⟨fun R=>-orderedSparseSignedBoxMoment v g t k pos false R,?_,?_⟩
      · simpa only [integral_neg,Pi.neg_apply,F,z] using hLim.neg
      · filter_upwards [hT] with R hbr
        have hneg := MeasureTheory.condExp_neg (μ:=μ) F (orderedCenteredRealOutside R path)
        filter_upwards [hbr,hneg] with w hw hn
        change μ[(-F) | orderedCenteredRealOutside R path] w≤_
        rw [hn,Pi.neg_apply]
        exact neg_le_neg hw.1
    · have hS : orderedSparseSignedTest z t k pos true = F := by
        funext w
        simp [orderedSparseSignedTest,F]
      rw [hS]
      refine ⟨orderedSparseSignedBoxMoment v g t k pos true,hLim,?_⟩
      filter_upwards [hT] with R hbr
      filter_upwards [hbr] with w hw
      exact hw.2

end TFIMCKG
