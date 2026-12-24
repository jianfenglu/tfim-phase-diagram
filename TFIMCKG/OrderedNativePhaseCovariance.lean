module
public import TFIMCKG.OrderedShiftedBoxLimit
public import TFIMCKG.OrderedPureLimitFlipMean

/-! Transport finite- and limit-law symmetries back to the exact
physical seam spin and integrated column. All equalities under a
pure law are for its given finite-jump support. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal ENNReal Topology Interval
variable {Ω Ωu : Type} [MeasurableSpace Ω] [MeasurableSpace Ωu]

theorem orderedPhysicalSpinMean_shift (μ : Measure Ω)
    (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hR : Measurable (fun w=>orderedWorldlineRationalRead (P w))) (c : ℤ×ℤ)
    (hS : (μ.map (fun w=>orderedWorldlineRationalRead (P w))).map (orderedRationalGlobalShift c)=
      μ.map (fun w=>orderedWorldlineRationalRead (P w))) :
    (∫w,orderedPhysicalSpatialSpin P c w ∂μ)=
      (∫w,orderedPhysicalSpatialSpin P (0,0) w ∂μ) := by
  let R : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
  let ν := μ.map R
  let F : OrderedGlobalRationalPath→ℝ := fun X=>spin (X ((0,0),orderedWorldlineZeroRational))
  have hF : Measurable F := (measurable_of_countable spin).comp (measurable_pi_apply _)
  have h0 : F∘R=orderedPhysicalSpatialSpin P (0,0) := by
    funext w
    simp [F,R,Function.comp_apply,orderedWorldlineRationalRead,orderedPhysicalSpatialSpin,orderedWorldlineZeroRational]
  have hc : F∘orderedRationalGlobalShift c∘R=orderedPhysicalSpatialSpin P c := by
    funext w
    have hz : ((0,0):ℤ×ℤ)=0 := rfl
    simp [F,R,Function.comp_apply,orderedRationalGlobalShift,orderedWorldlineRationalRead,
      orderedPhysicalSpatialSpin,orderedWorldlineZeroRational,hz]
  calc
    _ = ∫X,F X ∂ν.map (orderedRationalGlobalShift c) := by
      rw [integral_map (orderedRationalGlobalShift_measurable c).aemeasurable hF.aestronglyMeasurable]
      change (∫w,orderedPhysicalSpatialSpin P c w ∂μ) = ∫X,(F∘orderedRationalGlobalShift c) X ∂μ.map R
      rw [integral_map (show Measurable R from hR).aemeasurable
        (hF.comp (orderedRationalGlobalShift_measurable c)).aestronglyMeasurable]
      change (∫w,orderedPhysicalSpatialSpin P c w ∂μ)=∫w,(F∘orderedRationalGlobalShift c∘R) w ∂μ
      rw [hc]
    _ = ∫X,F X ∂ν := congrArg (fun ρ=>∫X,F X ∂ρ) hS
    _ = _ := by
      rw [integral_map hR.aemeasurable hF.aestronglyMeasurable]
      change (∫w,(F∘R) w ∂μ)=_
      rw [h0]

theorem orderedPhysicalColumnStationary_shift (μ : Measure Ω)
    (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hR : Measurable (fun w=>orderedWorldlineRationalRead (P w)))
    (hJ : orderedPhysicalWorldlineSupport μ P)
    (j : ℕ) (hS : (μ.map (fun w=>orderedWorldlineRationalRead (P w))).map
      (orderedRationalGlobalShift ((j:ℤ),0))=μ.map (fun w=>orderedWorldlineRationalRead (P w))) :
    Measure.map (orderedSparsePhysicalColumn P j) μ = Measure.map (orderedSparsePhysicalColumn P 0) μ := by
  let F : OrderedGlobalRationalPath→ℝ := fun X=>orderedRationalSpinColumn X (0,0)
  let R : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
  let T := orderedRationalGlobalShift ((j:ℤ),0)
  have hF : Measurable F := orderedRationalSpinColumn_measurable (0,0)
  have hT : Measurable T := orderedRationalGlobalShift_measurable _
  have hEq : F∘T∘R=orderedSparseRationalColumn P j := by
    funext w
    have hz : ((0,0):ℤ×ℤ)=0 := rfl
    unfold F T R orderedRationalGlobalShift orderedSparseRationalColumn orderedRationalSpinColumn
    simp only [Function.comp_apply,hz,zero_add]
  have h0 : F∘R=orderedSparseRationalColumn P 0 := by
    funext w
    change orderedRationalSpinColumn (R w) ((0:ℤ),0)=orderedRationalSpinColumn (R w) (((0:ℕ):ℤ),0)
    simp
  rw [←Measure.map_congr (orderedSparseRationalColumn_ae_eq μ P hJ j),
    ←Measure.map_congr (orderedSparseRationalColumn_ae_eq μ P hJ 0),←hEq,←h0]
  have hmR : Measurable R := hR
  calc
    _ = (μ.map R).map (F∘T) := (Measure.map_map (hF.comp hT) hmR).symm
    _ = ((μ.map R).map T).map F := (Measure.map_map hF hT).symm
    _ = (μ.map R).map F := congrArg (fun ρ=>ρ.map F) hS
    _ = _ := Measure.map_map hF hmR

theorem orderedPhysicalPureLimit_covariances
    (u v : ℝ) (g : ℝ≥0)
    (μu : Measure Ωu) [IsProbabilityMeasure μu]
    (U : Ωu→(ℤ×ℤ)→ℝ→Bool) (hRU : Measurable (fun w=>orderedWorldlineRationalRead (U w)))
    (μp μm : Measure Ω) [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (P : Ω→(ℤ×ℤ)→ℝ→Bool) (hR : Measurable (fun w=>orderedWorldlineRationalRead (P w)))
    (hJp : orderedPhysicalWorldlineSupport μp P) (hJm : orderedPhysicalWorldlineSupport μm P)
    (hU : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g u true)
      (μu.map (fun w=>orderedWorldlineRationalRead (U w))))
    (hP : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g v true)
      (μp.map (fun w=>orderedWorldlineRationalRead (P w))))
    (hM : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin false) g v false)
      (μm.map (fun w=>orderedWorldlineRationalRead (P w))))
    (squeezeU : OrderedPinnedFiniteShiftSqueeze g u) (squeezeV : OrderedPinnedFiniteShiftSqueeze g v) :
    (∀ x,(∫w,orderedPhysicalSpatialSpin U x w ∂μu)=(∫w,orderedPhysicalSpatialSpin U (0,0) w ∂μu)) ∧
    (∀ j,μp.map (orderedSparsePhysicalColumn P j)=μp.map (orderedSparsePhysicalColumn P 0)) ∧
    (∀ j,μm.map (orderedSparsePhysicalColumn P j)=μm.map (orderedSparsePhysicalColumn P 0)) ∧
    (∫w,orderedSparsePhysicalColumn P 0 w ∂μm)=-(∫w,orderedSparsePhysicalColumn P 0 w ∂μp) := by
  have hFlip := orderedAmbientPinnedLimit_flip g v _ _ hP hM
  have hSup := orderedAmbientPlusLimit_shift g u _ hU squeezeU
  have hSvp := orderedAmbientPlusLimit_shift g v _ hP squeezeV
  have hSvm := fun c=>orderedAmbientMinusLimit_shift_of_plus _ _ hFlip c (hSvp c)
  exact ⟨fun c=>orderedPhysicalSpinMean_shift μu U hRU c (hSup c),
    fun j=>orderedPhysicalColumnStationary_shift μp P hR hJp j (hSvp ((j:ℤ),0)),
    fun j=>orderedPhysicalColumnStationary_shift μm P hR hJm j (hSvm ((j:ℤ),0)),
    orderedPhysicalColumn_flip_mean μp μm P hR hJp hJm hFlip 0⟩

end TFIMCKG
