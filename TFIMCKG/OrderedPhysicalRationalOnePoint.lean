module
public import TFIMCKG.OrderedRationalPositiveWallComparison
public import TFIMCKG.OrderedWorldlineConstantPinKernel
public import TFIMCKG.OrderedAmbientGibbsPadding
public import TFIMCKG.OrderedPureSparseMomentFromMultitime

/-! At a deterministic rational mark, the true signed Poisson one-point
with a constant wall is the same exact fixed-box quantum one-point as at
time zero. The mesh is cofinal and its selected read is exactly the mark,
so this does not assert full time-stationarity of path laws. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal NNRat Topology Interval BigOperators

theorem orderedPoisson_constKernel_rationalSpinMoment
    {V E H : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype E] [Fintype H]
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (s d : E→V) (collar : H→V) (K : ℝ) (x : V)
    (b : Bool) (q : OrderedWorldlineRationalTime) :
    orderedWorldlineTiltMean (orderedUniformPoissonWorldline V g)
      (fun w=>orderedWorldlineSignedEnergy s d collar K (orderedPoissonWorldlinePath w) (fun _ _=>b))
      (fun w=>spin (orderedPoissonWorldlinePath w x (q.val:ℝ))) =
    orderedLocalGhostQuantumMean s d collar (fun _=>K) (fun _=>K*spin b) (g:ℝ) x := by
  obtain ⟨M,j,hM,hj⟩ := orderedFiniteRationalTimes_cofinalMesh (fun _ : Unit=>q)
  let i (n : ℕ) := j n ()
  have hTime (n : ℕ) : orderedWorldlineStepTime (M n) (i n)=(q.val:ℝ) := hj n ()
  let r := orderedUniformPoissonRate V g
  let p := orderedUniformPoissonTag V
  let ν := orderedUniformPoissonWorldline V g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability r p
    (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g)
  let ext : H→ℝ→Bool := fun _ _=>b
  let E0 := fun w : OrderedPoissonWorldlineSample V=>
    orderedWorldlineSignedEnergy s d collar K (orderedPoissonWorldlinePath w) ext
  let EM := fun n (w : OrderedPoissonWorldlineSample V)=>
    orderedWorldlineSignedMeshEnergy (M n) s d collar K ext
      (orderedWorldlineRead orderedPoissonWorldlinePath (M n) w)
  let F := fun w : OrderedPoissonWorldlineSample V=>spin (orderedPoissonWorldlinePath w x (q.val:ℝ))
  let FM := fun n (σ : SpinConfig (GraphFKVertex V (M n)))=>spin (σ (x,i n))
  have hF : Measurable F := (measurable_of_countable spin).comp
    (orderedPoissonWorldlinePath_measurable x (q.val:ℝ))
  have hFb : ∀ᵐ w ∂ν,|F w|≤1 := ae_of_all _ (fun w=>by
    unfold F; cases orderedPoissonWorldlinePath w x (q.val:ℝ) <;> norm_num [spin])
  let R := Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d collar K ext
    (fun _=>orderedFiniteJump_const (spin b)))
  have hPois : Tendsto (fun n=>orderedWorldlineTiltMean ν (EM n) F) atTop
      (𝓝 (orderedWorldlineTiltMean ν E0 F)) := by
    apply orderedWorldlineTiltMean_tendsto ν EM (fun _=>F) E0 F R.C 1 (by norm_num)
      (fun n=>R.measMesh (M n)) (fun _=>hF) R.measEnergy hF
      (fun n=>R.boundMesh (M n)) (fun _=>hFb) R.boundEnergy
    · filter_upwards [R.limitEnergy] with w hw
      exact hw.comp hM
    · exact ae_of_all _ (fun _=>tendsto_const_nhds)
  let U := orderedWorldlineUnweightedMeshRegistration_actualPoisson s d r p
    (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g) hg
  have hReg (n : ℕ) := orderedWorldlineSignedMeshRegistration_of_unweighted ν
    orderedPoissonWorldlinePath s d collar K (g:ℝ) ext U (M n) (FM n)
  have hMesh (n : ℕ) : orderedWorldlineTiltMean ν (EM n) F =
      orderedLocalGhostMeshMean (M n) s d collar (fun _=>K) (fun _=>K*spin b) (g:ℝ) x 0 := by
    have he : (fun w : OrderedPoissonWorldlineSample V=>
        FM n (orderedWorldlineRead orderedPoissonWorldlinePath (M n) w))=F := by
      funext w
      simp only [FM,orderedWorldlineRead,hTime,F]
    have h := hReg n
    rw [he] at h
    change orderedSignedWorldlineMeshMean (M n) s d collar K (g:ℝ) (fun _ _=>b) (FM n)=
      orderedWorldlineTiltMean ν (EM n) F at h
    rw [←h]
    unfold orderedSignedWorldlineMeshMean
    rw [orderedWorldlineConstField_eq_ghost,←orderedLocalGhostMeshMean_as_Ising
      (M n) s d collar (fun _=>K) (fun _=>K*spin b) (g:ℝ) x (i n)]
    exact ghostTrotterConnection_eq_timeZero (M n) s d collar (fun _=>K) (g:ℝ)
      (fun _=>K*spin b) x (i n)
  have hQ := (orderedLocalGhostMeshMean_tendsto s d collar (fun _=>K) (fun _=>K*spin b)
    (g:ℝ) hg x (fun _=>0)).comp hM
  exact tendsto_nhds_unique hPois (hQ.congr (fun n=>(hMesh n).symm))

theorem orderedAmbientRationalPinned_onePoint_eq_zero (R : ℕ) (pad b : Bool)
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (x : Site (2*R+1))
    (q : OrderedWorldlineRationalTime) :
    (∫ X,spin (X (orderedCenteredPhysicalSite R x,q)) ∂orderedAmbientRationalGibbs R (.pin b) g K pad)=
      ∫ X,spin (X (orderedCenteredPhysicalSite R x,orderedWorldlineZeroRational))
        ∂orderedAmbientRationalGibbs R (.pin b) g K pad := by
  let V := Site (2*R+1)
  let s := orderedRectBondSrc (n:=2*R) (h:=2*R)
  let d := orderedRectBondDst (n:=2*R) (h:=2*R)
  let c := orderedAmbientBoxWallAnchor R (.pin b)
  let ν := orderedUniformPoissonWorldline V g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g)
  let E := fun w : OrderedPoissonWorldlineSample V=>
    orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath w) (fun _ _=>b)
  let Q := orderedLocalGhostQuantumMean s d c (fun _=>K) (fun _=>K*spin b) (g:ℝ) x
  have hE : Measurable E := (Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d c K
    (fun _ _=>b) (fun _=>orderedFiniteJump_const (spin b)))).measEnergy
  have hAny (u : OrderedWorldlineRationalTime) :
      (∫ X,spin (X (orderedCenteredPhysicalSite R x,u)) ∂orderedAmbientRationalGibbs R (.pin b) g K pad)=Q := by
    let F := fun w : OrderedPoissonWorldlineSample V=>spin (orderedPoissonWorldlinePath w x (u.val:ℝ))
    let G := fun X : OrderedGlobalRationalPath=>spin (X (orderedCenteredPhysicalSite R x,u))
    have hGm : Measurable G := (measurable_of_countable spin).comp (measurable_pi_apply _)
    have hFG (w : OrderedPoissonWorldlineSample V) : G (orderedAmbientRationalReadout R pad w)=F w := by
      unfold F G orderedAmbientRationalReadout
      rw [orderedAmbientRationalPad_read]
      rfl
    change (∫ X,G X ∂orderedAmbientRationalGibbs R (.pin b) g K pad)=Q
    rw [orderedAmbientRationalGibbs,integral_map (orderedAmbientRationalReadout_measurable R pad).aemeasurable
      hGm.aestronglyMeasurable]
    simp_rw [hFG]
    change (∫w,F w ∂orderedNormalizedGibbsWeight ν E)=Q
    rw [orderedNormalizedGibbs_integral_eq_tiltMean ν E F hE _
      (fun w=>orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath w) (fun _ _=>b))]
    exact orderedPoisson_constKernel_rationalSpinMoment g hg s d c K x b u
  exact (hAny q).trans (hAny orderedWorldlineZeroRational).symm

end TFIMCKG
