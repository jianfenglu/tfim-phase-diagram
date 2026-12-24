module
public import TFIMCKG.OrderedCylinderLimitCovariance

/-! Transport finite- and limit-law symmetries back to the exact
physical seam spin and integrated column. All equalities under a
pure law are for its given finite-jump support. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal ENNReal Topology Interval
variable {Ω Ωu : Type} [MeasurableSpace Ω] [MeasurableSpace Ωu]

theorem orderedPhysicalColumn_flip_mean
    (μp μm : Measure Ω) (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hR : Measurable (fun w=>orderedWorldlineRationalRead (P w)))
    (hJp : orderedPhysicalWorldlineSupport μp P) (hJm : orderedPhysicalWorldlineSupport μm P)
    (hflip : (μp.map (fun w=>orderedWorldlineRationalRead (P w))).map orderedRationalGlobalSpinFlip =
      μm.map (fun w=>orderedWorldlineRationalRead (P w))) (j : ℕ) :
    (∫w,orderedSparsePhysicalColumn P j w ∂μm)=
      -(∫w,orderedSparsePhysicalColumn P j w ∂μp) := by
  let R : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
  let x : ℤ×ℤ := ((j:ℤ),0)
  let F : OrderedGlobalRationalPath→ℝ := fun X=>orderedRationalSpinColumn X x
  have hF : Measurable F := orderedRationalSpinColumn_measurable x
  have hAct : F∘orderedRationalGlobalSpinFlip∘R =ᵐ[μp] -(orderedSparsePhysicalColumn P j) := by
    filter_upwards [hJp x] with w hw
    have hs (b : Bool) : spin (!b)=-spin b := by cases b <;> norm_num [spin]
    have hneg : OrderedFiniteJump (fun t=>spin (!(P w x t))) := by
      obtain ⟨S,hS⟩ := hw
      refine ⟨S,fun t ht=>?_⟩
      filter_upwards [hS t ht] with z hz
      rw [hs,hs,hz]
    change orderedRationalSpinColumn
      (orderedWorldlineRationalRead (fun y s=> !(P w y s))) x =
      -(∫s in (0:ℝ)..1,spin (P w x s))
    rw [orderedRationalSpinColumn_read _ _ hneg]
    simp_rw [hs,intervalIntegral.integral_neg]
  calc
    _ = ∫w,F (R w) ∂μm := (integral_congr_ae (orderedSparseRationalColumn_ae_eq μm P hJm j)).symm
    _ = ∫X,F X ∂μm.map R := (integral_map hR.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫X,F X ∂(μp.map R).map orderedRationalGlobalSpinFlip := by rw [hflip]
    _ = ∫w,(F∘orderedRationalGlobalSpinFlip∘R) w ∂μp := by
      rw [integral_map orderedRationalGlobalSpinFlip_measurable.aemeasurable hF.aestronglyMeasurable]
      change (∫X,(F∘orderedRationalGlobalSpinFlip) X ∂μp.map R)=_
      exact integral_map (show Measurable R from hR).aemeasurable
        (hF.comp orderedRationalGlobalSpinFlip_measurable).aestronglyMeasurable
    _ = _ := (integral_congr_ae hAct).trans (integral_neg _)

theorem orderedPhysicalOrderedPureLimit_flip_mean
    (g : ℝ≥0) (v : ℝ) (μp μm : Measure Ω) [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hR : Measurable (fun w=>orderedWorldlineRationalRead (P w)))
    (hJp : orderedPhysicalWorldlineSupport μp P) (hJm : orderedPhysicalWorldlineSupport μm P)
    (hp : OrderedMultitimeCylinderConvergence
      (fun n=>orderedAmbientRationalGibbs n (.pin true) g v true)
      (μp.map (fun w=>orderedWorldlineRationalRead (P w))))
    (hm : OrderedMultitimeCylinderConvergence
      (fun n=>orderedAmbientRationalGibbs n (.pin false) g v false)
      (μm.map (fun w=>orderedWorldlineRationalRead (P w)))) (j : ℕ) :
    (∫w,orderedSparsePhysicalColumn P j w ∂μm)=
      -(∫w,orderedSparsePhysicalColumn P j w ∂μp) :=
  orderedPhysicalColumn_flip_mean μp μm P hR hJp hJm
    (orderedAmbientPinnedLimit_flip g v _ _ hp hm) j

end TFIMCKG
