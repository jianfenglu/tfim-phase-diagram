module
public import TFIMCKG.OrderedPhysicalFiniteApproxObservables
public import TFIMCKG.OrderedCenteredSparseFromReal

/-! The two ordinary pure-phase moment limits are the universal
cylinder case of the same grid theorem. The exact finite constant
sign moment uses the literal canonical ambient Gibbs law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal ENNReal Topology BigOperators Interval

theorem orderedNormalizedGibbs_integral_eq_tiltMean {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E F : Ω→ℝ) (hE : Measurable E)
    (C : ℝ) (hB : ∀ w,|E w|≤C) :
    (∫w,F w ∂orderedNormalizedGibbsWeight μ E)=orderedWorldlineTiltMean μ E F := by
  let W := Real.exp∘E
  let z := ∫w,W w ∂μ
  have hW : Measurable W := Real.measurable_exp.comp hE
  have hWi : Integrable W μ :=
    (integrable_const (Real.exp C)).mono' hW.aestronglyMeasurable (ae_of_all _ (fun w=>by
      change ‖Real.exp (E w)‖≤Real.exp C
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (hB w)).2))
  have hz : 0<z := (Real.exp_pos (-C)).trans_le (by
    unfold z
    simpa using integral_mono (integrable_const (Real.exp (-C))) hWi
      (fun w=>Real.exp_le_exp.mpr (abs_le.mp (hB w)).1))
  change (∫w,F w ∂μ.withDensity (fun a=>ENNReal.ofReal (W a/z)))=
    (∫w,W w*F w ∂μ)/z
  rw [integral_withDensity_eq_integral_toReal_smul ((hW.div_const z).ennreal_ofReal)
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  have hI : (∫w,(ENNReal.ofReal (W w/z)).toReal • F w ∂μ)=
      z⁻¹*(∫w,W w*F w ∂μ) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun w=>by
      change (ENNReal.ofReal (W w/z)).toReal • F w = z⁻¹ * (W w * F w)
      have hW0 : 0 ≤ W w := (Real.exp_pos _).le
      rw [ENNReal.toReal_ofReal (div_nonneg hW0 hz.le),smul_eq_mul,div_eq_mul_inv]
      ring)
  rw [hI]
  ring

theorem orderedAmbientRationalPad_read (r : ℕ) (pad : Bool)
    (X : OrderedRationalRodArray (Site (2*r+1))) (x : Site (2*r+1))
    (t : OrderedWorldlineRationalTime) :
    orderedAmbientRationalPad r pad X (orderedCenteredPhysicalSite r x,t)=X (x,t) := by
  unfold orderedAmbientRationalPad
  have hx : ∃ y,orderedCenteredPhysicalSite r y=orderedCenteredPhysicalSite r x := ⟨x,rfl⟩
  rw [dite_eq_left hx,orderedCenteredPhysicalSite_inj r hx.choose_spec]

theorem orderedSparseSignedBoxMoment_eq_ambient (r : ℕ) (upper : Bool) (g : ℝ≥0)
    (hg : 0<(g:ℝ)) (K t : ℝ) (k : ℕ) (pos : Fin k→ℕ) (hFit : ∀ j,pos j≤r) :
    (∫ X,orderedRationalSparseTilt k (fun j=>((pos j:ℤ),0)) t X
      ∂orderedAmbientRationalGibbs r (.pin upper) g K upper) =
      orderedSparseSignedBoxMoment K g t k pos upper r := by
  let A := Site (2*r+1)
  let ν := orderedUniformPoissonWorldline A g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g)
  let f : OrderedGlobalRationalPath→ℝ := orderedRationalSparseTilt k (fun j=>((pos j:ℤ),0)) t
  let loc := orderedSparseBoxPosition r∘pos
  let F := orderedPoissonPhysicalSparseTilt k loc t
  let s := orderedRectBondSrc (n:=2*r) (h:=2*r)
  let d := orderedRectBondDst (n:=2*r) (h:=2*r)
  let c := criticalExitInner r
  let E (w : OrderedPoissonWorldlineSample A) :=
    orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath w) (fun _ _=>upper)
  have hE : Measurable E := (Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d c K
    (fun _ _=>upper) (fun _=>orderedFiniteJump_const _))).measEnergy
  have hf : Measurable f := orderedRationalSparseTilt_measurable k _ t
  have hF : f∘orderedAmbientRationalReadout r upper=F := by
    funext w
    have hCol (j : Fin k) :
        (fun q=>orderedAmbientRationalReadout r upper w (((pos j:ℤ),0),q)) =
          fun q=>orderedPoissonWorldlinePath w (loc j) (q.val:ℝ) := by
      funext q
      have hPhysical : orderedCenteredPhysicalSite r (loc j)=((pos j:ℤ),0) :=
        orderedSparseBoxPosition_physical r (pos j) (hFit j)
      change orderedAmbientRationalPad r upper (orderedWorldlineRationalRead (orderedPoissonWorldlinePath w))
        (((pos j:ℤ),0),q)=_
      rw [←hPhysical,orderedAmbientRationalPad_read] <;> rfl
    change orderedRationalSparseTilt k (fun j=>((pos j:ℤ),0)) t
      (orderedAmbientRationalReadout r upper w)=F w
    rw [show F w = orderedRationalSparseTilt k loc t
      (orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)) from
      (orderedRationalSparseTilt_read k loc t (orderedPoissonWorldlinePath w)
        (fun j=>orderedPoissonWorldline_spin_finiteJump w (loc j))).symm]
    unfold orderedRationalSparseTilt
    apply congrArg Real.exp
    apply congrArg (fun a : ℝ => t*a)
    refine Finset.sum_congr rfl (fun j _=>?_ )
    exact congrArg (fun f : OrderedWorldlineRationalTime → Bool =>
      max (-1) (min 1 (Filter.limsup (fun M => orderedRationalSpinMeshAverage M (fun q => spin (f q))) atTop))) (hCol j)
  change (∫X,f X ∂(orderedNormalizedGibbsWeight ν E).map (orderedAmbientRationalReadout r upper))=_
  rw [integral_map (orderedAmbientRationalReadout_measurable r upper).aemeasurable hf.aestronglyMeasurable]
  change (∫w,(f∘orderedAmbientRationalReadout r upper) w ∂orderedNormalizedGibbsWeight ν E)=_
  rw [hF,orderedNormalizedGibbs_integral_eq_tiltMean ν E F hE _ (fun w=>
    orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath w) (fun _ _=>upper))]
  exact orderedPoisson_constKernel_sparseMoment _ _ (orderedUniformPoissonTag_sum A) g
    (orderedUniformPoissonRate_tag A g) hg s d c K t k loc (criticalBoxCenter r) upper

theorem orderedPureSparseMoment_tendsto_of_multitime {Ω : Type} [MeasurableSpace Ω]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (upper : Bool) (g : ℝ≥0) (hg : 0<(g:ℝ)) (K t : ℝ) (k : ℕ) (pos : Fin k→ℕ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hRead : Measurable (fun w=>orderedWorldlineRationalRead (P w)))
    (hSupport : orderedPhysicalWorldlineSupport μ P)
    (hConv : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin upper) g K upper)
      (μ.map (fun w=>orderedWorldlineRationalRead (P w)))) :
    Tendsto (orderedSparseSignedBoxMoment K g t k pos upper) atTop
      (𝓝 (∫w,orderedSparseColumnTilt (orderedSparsePhysicalColumn P) t k pos w ∂μ)) := by
  let loc : Fin k→ℤ×ℤ := fun j=>((pos j:ℤ),0)
  let F := orderedRationalSparseTilt k loc t
  let A := orderedAmbientSparseRodApproximation t k loc
  let R : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
  have hf : Measurable F := orderedRationalSparseTilt_measurable k loc t
  have hUni : OrderedFiniteRationalObservable
      (Set.univ.indicator (1 : OrderedGlobalRationalPath→ℝ)) :=
    orderedFiniteRationalObservable_cylinder_ind Set.univ (univ_mem_measurableCylinders _)
  have hLim := orderedAmbientRodApprox_weighted_limit loc F A (.pin upper) upper g K
    μ P hRead hSupport hConv Set.univ MeasurableSet.univ hUni
  simp only [Measure.restrict_univ] at hLim
  have he : (∫X,F X ∂μ.map R)=
      ∫w,orderedSparseColumnTilt (orderedSparsePhysicalColumn P) t k pos w ∂μ := by
    rw [integral_map (show Measurable R from hRead).aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hSupport] with w hw
    exact orderedRationalSparseTilt_read k loc t (P w) (fun j=>hw (loc j))
  rw [he] at hLim
  exact hLim.congr' ((orderedSparseCenteredPositions_eventually k pos).mono
    (fun r hr=>orderedSparseSignedBoxMoment_eq_ambient r upper g hg K t k pos hr))

end TFIMCKG
