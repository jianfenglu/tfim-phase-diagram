module
public import TFIMCKG.OrderedSparseCanonicalInsertionMesh

/-! The same normalized finite Poisson worldline law supplies both raw
quantum insertions. Spatial free versus plus is separate from the
periodic imaginary-time circle, which is used in both laws. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal Topology Interval BigOperators

theorem orderedCanonicalSparseRawMesh_tendsto
    (wallPlus : Bool) (R k : ℕ) (pos : Fin k→ℕ) (K g t : ℝ) (hg : 0<g) (b : Bool) :
    Tendsto (fun M=>orderedCanonicalSparseRawMesh wallPlus R k M pos K g t b) atTop
      (𝓝 (orderedCanonicalSparseRawQuantum wallPlus R k pos K g t b)) := by
  cases wallPlus
  · exact orderedSparseRawMeshMoment_tendsto _ _ _ _ _ _ g hg _ b
  · exact orderedSparseRawMeshMoment_tendsto _ _ _ _ _ _ g hg _ b

theorem orderedPoisson_canonicalRawInsertion_exact
    (wallPlus : Bool) (R k : ℕ) (pos : Fin k→ℕ) (hFit : ∀ j,pos j≤R)
    (hi : Function.Injective pos) (K t : ℝ) (g : ℝ≥0) (hg : 0<(g:ℝ)) (b : Bool) :
    (∫ w,orderedPoissonSparseSpinInsertion b (criticalBoxCenter R) k (orderedSparseBoxPosition R∘pos) t w
      ∂orderedAmbientMarkedGibbs R (orderedCanonicalRawWall wallPlus) g K)=
    orderedCanonicalSparseRawQuantum wallPlus R k pos K g t b := by
  let A := Site (2*R+1)
  let p := orderedUniformPoissonTag A
  let r := orderedUniformPoissonRate A g
  let ν := orderedUniformPoissonWorldline A g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability r p
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g)
  let wall := orderedCanonicalRawWall wallPlus
  let s := orderedRectBondSrc (n:=2*R) (h:=2*R)
  let d := orderedRectBondDst (n:=2*R) (h:=2*R)
  let c := orderedAmbientBoxWallAnchor R wall
  let ext := orderedBoxWallFixedPath R wall
  let loc := orderedSparseBoxPosition R∘pos
  let FM := fun M=>orderedMeshSparseSpinInsertion M b (criticalBoxCenter R) k loc t
  let F := orderedPoissonSparseSpinInsertion b (criticalBoxCenter R) k loc t
  let E := fun w => orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath w) ext
  let T := orderedPoissonSparseSpinInsertion_Riemann ν b (criticalBoxCenter R) k loc t
  let H := Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d c K ext
    (orderedBoxWallFixedPath_finiteJump R wall))
  have hP := orderedWorldlineRawSignedRiemann_tiltLimit ν orderedPoissonWorldlinePath s d c K ext FM F H T
  let U := orderedWorldlineUnweightedMeshRegistration_actualPoisson s d r p
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g) hg
  have hReg := orderedWorldlineSignedMeshRegistration_of_unweighted ν orderedPoissonWorldlinePath s d c K
    (g:ℝ) ext U
  have hM := (orderedCanonicalSparseRawMesh_tendsto wallPlus R k pos K g t hg b).congr (fun M=>by
    exact (orderedSparseCanonicalRawMesh_eq_signedMean wallPlus R k M pos hFit hi K g t b).trans
      (hReg M (FM M)))
  change (∫w,F w ∂orderedNormalizedGibbsWeight ν E)=_
  rw [orderedNormalizedGibbs_integral_eq_tiltMean ν E F H.measEnergy _
    (fun w=>orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath w) ext)]
  exact tendsto_nhds_unique hP hM

def orderedGlobalRawSparseTest (b : Bool) (k : ℕ) (pos : Fin k→ℕ) (t : ℝ)
    (X : OrderedGlobalRationalPath) : ℝ :=
  orderedRationalInsertedSpin b (0,0) X *
    orderedRationalSparseTilt k (fun j=>((pos j:ℤ),0)) t X

theorem orderedCanonicalSparseRaw_eq_ambient
    (wallPlus : Bool) (R k : ℕ) (pos : Fin k→ℕ) (hFit : ∀ j,pos j≤R)
    (hi : Function.Injective pos) (K t : ℝ) (g : ℝ≥0) (hg : 0<(g:ℝ)) (b : Bool) :
    (∫X,orderedGlobalRawSparseTest b k pos t X
      ∂orderedAmbientRationalGibbs R (orderedCanonicalRawWall wallPlus) g K wallPlus)=
    orderedCanonicalSparseRawQuantum wallPlus R k pos K g t b := by
  let G := orderedGlobalRawSparseTest b k pos t
  let loc := orderedSparseBoxPosition R∘pos
  have hG : Measurable G := (orderedAmbientRodApproximation_mul_spin
    (fun j=>((pos j:ℤ),0)) _ (orderedAmbientSparseRodApproximation t k (fun j=>((pos j:ℤ),0))) b (0,0)).measurable
  rw [orderedAmbientRationalGibbs,integral_map (orderedAmbientRationalReadout_measurable R wallPlus).aemeasurable
    hG.aestronglyMeasurable]
  have hF : (fun w=>G (orderedAmbientRationalReadout R wallPlus w))=
      orderedPoissonSparseSpinInsertion b (criticalBoxCenter R) k loc t := by
    funext w
    unfold G orderedGlobalRawSparseTest orderedPoissonSparseSpinInsertion
    have hx : orderedCenteredPhysicalSite R (criticalBoxCenter R)=(0,0) := by
      ext <;> simp [orderedCenteredPhysicalSite,criticalBoxCenter]
    have hs : orderedRationalInsertedSpin b ((0:ℤ),0) (orderedAmbientRationalReadout R wallPlus w)=
        (if b then spin (orderedPoissonWorldlinePath w (criticalBoxCenter R) 0) else 1) := by
      unfold orderedRationalInsertedSpin orderedAmbientRationalReadout
      rw [←hx,orderedAmbientRationalPad_read]
      simp [orderedWorldlineRationalRead,orderedWorldlineZeroRational]
    rw [hs]
    apply congrArg (fun a : ℝ=>(if b then spin (orderedPoissonWorldlinePath w (criticalBoxCenter R) 0) else 1)*a)
    rw [show orderedPoissonPhysicalSparseTilt k loc t w = orderedRationalSparseTilt k loc t
      (orderedWorldlineRationalRead (orderedPoissonWorldlinePath w)) from
      (orderedRationalSparseTilt_read k loc t (orderedPoissonWorldlinePath w)
        (fun j=>orderedPoissonWorldline_spin_finiteJump w (loc j))).symm]
    unfold orderedRationalSparseTilt
    apply congrArg Real.exp
    apply congrArg (fun a : ℝ => t*a)
    refine Finset.sum_congr rfl (fun j _=>?_ )
    have hCol :
        (fun q=>orderedAmbientRationalReadout R wallPlus w (((pos j:ℤ),0),q)) =
          fun q=>orderedPoissonWorldlinePath w (loc j) (q.val:ℝ) := by
      funext q
      have hPhysical : orderedCenteredPhysicalSite R (loc j)=((pos j:ℤ),0) :=
        orderedSparseBoxPosition_physical R (pos j) (hFit j)
      unfold orderedAmbientRationalReadout
      rw [←hPhysical,orderedAmbientRationalPad_read]
      rfl
    exact congrArg (fun f : OrderedWorldlineRationalTime → Bool =>
      max (-1) (min 1 (Filter.limsup (fun M => orderedRationalSpinMeshAverage M (fun q => spin (f q))) atTop))) hCol
  change (∫w,(fun w=>G (orderedAmbientRationalReadout R wallPlus w)) w ∂_)=_
  rw [hF]
  exact orderedPoisson_canonicalRawInsertion_exact wallPlus R k pos hFit hi K t g hg b

theorem orderedCanonicalRawSparse_tendsto_of_multitime {Ω : Type} [MeasurableSpace Ω]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (wallPlus : Bool) (g : ℝ≥0) (hg : 0<(g:ℝ)) (K t : ℝ) (k : ℕ) (pos : Fin k→ℕ)
    (hi : Function.Injective pos) (b : Bool)
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Ω→(ℤ×ℤ)→ℝ→Bool)
    (hRead : Measurable (fun w=>orderedWorldlineRationalRead (P w)))
    (hSupport : orderedPhysicalWorldlineSupport μ P)
    (hConv : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (orderedCanonicalRawWall wallPlus) g K wallPlus)
      (μ.map (fun w=>orderedWorldlineRationalRead (P w)))) :
    Tendsto (fun R=>orderedCanonicalSparseRawQuantum wallPlus R k pos K g t b) atTop
      (𝓝 (∫w,orderedSparseInsertedObservable (orderedSparsePhysicalColumn P)
        (orderedPhysicalSpatialSpin P (0,0)) t k pos b w ∂μ)) := by
  let loc : Fin k→ℤ×ℤ := fun j=>((pos j:ℤ),0)
  let F := orderedGlobalRawSparseTest b k pos t
  let A : OrderedAmbientRodApproximation loc F := orderedAmbientRodApproximation_mul_spin
    loc _ (orderedAmbientSparseRodApproximation t k loc) b (0,0)
  let R : Ω→OrderedGlobalRationalPath := fun w=>orderedWorldlineRationalRead (P w)
  have hUni : OrderedFiniteRationalObservable
      (Set.univ.indicator (1 : OrderedGlobalRationalPath→ℝ)) :=
    orderedFiniteRationalObservable_cylinder_ind Set.univ (univ_mem_measurableCylinders _)
  have hLim := orderedAmbientRodApprox_weighted_limit loc F A (orderedCanonicalRawWall wallPlus)
    wallPlus g K μ P hRead hSupport hConv Set.univ MeasurableSet.univ hUni
  simp only [Measure.restrict_univ] at hLim
  have he : (∫X,F X ∂μ.map R)= ∫w,orderedSparseInsertedObservable
      (orderedSparsePhysicalColumn P) (orderedPhysicalSpatialSpin P (0,0)) t k pos b w ∂μ := by
    rw [integral_map (show Measurable R from hRead).aemeasurable A.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hSupport] with w hw
    unfold F orderedGlobalRawSparseTest orderedSparseInsertedObservable
    have hs : orderedRationalInsertedSpin b ((0:ℤ),0) (R w)=
        (if b then orderedPhysicalSpatialSpin P (0,0) w else 1) := by
      simp [R,orderedRationalInsertedSpin,orderedWorldlineRationalRead,orderedWorldlineZeroRational,
        orderedPhysicalSpatialSpin]
    rw [hs]
    exact congrArg (fun a : ℝ=>(if b then orderedPhysicalSpatialSpin P (0,0) w else 1)*a)
      (orderedRationalSparseTilt_read k loc t (P w) (fun j=>hw (loc j)))
  rw [he] at hLim
  exact hLim.congr' ((orderedSparseCenteredPositions_eventually k pos).mono
    (fun r hr=>orderedCanonicalSparseRaw_eq_ambient wallPlus r k pos hr hi K t g hg b))

end TFIMCKG
