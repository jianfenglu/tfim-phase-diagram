module
public import TFIMCKG.OrderedBGPositiveFieldUnits
public import TFIMCKG.OrderedCanonicalColumnMeanAtZero
public import TFIMCKG.OrderedPinnedRationalPhaseExistence

/-! Match only the centered one-point needed by the slow lane, retaining
the distinction between the external longitudinal-field limit and the
physical plus-wall limit. No free/wired equality is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology NNReal Interval Pointwise

/-- Literal observed finite mean with every true crossing bond attached
to the constant plus exterior rod. -/
def orderedBGFinitePlusGhostMean (R : ℕ) (K : ℝ) (g : ℝ≥0) : ℝ :=
  orderedLocalGhostQuantumMean (orderedRectBondSrc (n:=2*R) (h:=2*R))
    orderedRectBondDst (orderedAmbientBoxWallAnchor R (.pin true))
    (fun _=>K) (fun _=>K) (g:ℝ) (criticalBoxCenter R)

set_option maxHeartbeats 800000 in
theorem orderedBGFinitePlusRational_origin_eq_ghost
    (R : ℕ) (K : ℝ) (g : ℝ≥0) (hg : 0<(g:ℝ)) :
    (∫ X,spin (X ((0,0),orderedWorldlineZeroRational))
      ∂orderedAmbientRationalGibbs R (.pin true) g K true)=
      orderedBGFinitePlusGhostMean R K g := by
  let V := Site (2*R+1)
  let x := criticalBoxCenter R
  let s := orderedRectBondSrc (n:=2*R) (h:=2*R)
  let d := orderedRectBondDst (n:=2*R) (h:=2*R)
  let c := orderedAmbientBoxWallAnchor R (.pin true)
  let ν := orderedUniformPoissonWorldline V g
  let _ : IsProbabilityMeasure ν := orderedPoissonWorldlineBridge_isProbability _ _
    (orderedUniformPoissonTag_sum V) g (orderedUniformPoissonRate_tag V g)
  let E := fun w : OrderedPoissonWorldlineSample V=>
    orderedWorldlineSignedEnergy s d c K (orderedPoissonWorldlinePath w) (fun _ _=>true)
  let q := orderedWorldlineZeroRational
  let F := fun w : OrderedPoissonWorldlineSample V=>spin (orderedPoissonWorldlinePath w x (q.val:ℝ))
  let G := fun X : OrderedGlobalRationalPath=>spin (X ((0,0),q))
  have hx : orderedCenteredPhysicalSite R x=(0,0) := by
    ext <;> simp [x,orderedCenteredPhysicalSite,criticalBoxCenter]
  have hGm : Measurable G := (measurable_of_countable spin).comp (measurable_pi_apply _)
  have hFG (w : OrderedPoissonWorldlineSample V) : G (orderedAmbientRationalReadout R true w)=F w := by
    unfold F G orderedAmbientRationalReadout
    rw [←hx,orderedAmbientRationalPad_read]
    rfl
  have hE : Measurable E := (Classical.choice (orderedPoissonPhysicalSignedRiemann ν s d c K
    (fun _ _=>true) (fun _=>orderedFiniteJump_const (spin true)))).measEnergy
  change (∫ X,G X ∂orderedAmbientRationalGibbs R (.pin true) g K true)=_
  rw [orderedAmbientRationalGibbs,integral_map (orderedAmbientRationalReadout_measurable R true).aemeasurable
    hGm.aestronglyMeasurable]
  simp_rw [hFG]
  change (∫ w,F w ∂orderedNormalizedGibbsWeight ν E)=_
  rw [orderedNormalizedGibbs_integral_eq_tiltMean ν E F hE _
    (fun w=>orderedSignedEnergy_abs_bound s d c K (orderedPoissonWorldlinePath w) (fun _ _=>true))]
  have he : (fun _ : orderedBoxWallLabel R (.pin true)=>K*spin true)=(fun _=>K) := by
    funext _
    rw [show spin true=1 from rfl,mul_one]
  have H := orderedPoisson_constKernel_rationalSpinMoment g hg s d c K x true q
  rw [he] at H
  exact H

/-- The two supplied pieces of the usual wired continuum identity.
B(ρ,R) is the wired origin-to-halo-arm on the period-g box B_(R+1).
The finite native register is only the one-point, not equality of
infinite path laws. The second field is the wired arm thermodynamic
limit and Eq. (6.5) of Björnberg–Grimmett. -/
structure OrderedBGWiredOnePointRegistration (g : ℝ≥0) (B : ℝ→ℕ→ℝ) (m : ℝ→ℝ) : Prop where
  matchFinite : ∀ ρ,0≤ρ → ∀ R,
    B ρ R=orderedBGFinitePlusGhostMean R ((g:ℝ)*ρ/2) g
  wiredLimit : ∀ ρ,0≤ρ → Tendsto (B ρ) atTop (𝓝 (m ρ))

theorem ordered_BG_rational_plus_origin_eq
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (ρ : ℝ) (hρ : 0≤ρ) (B : ℝ→ℕ→ℝ) (m : ℝ→ℝ)
    (hWired : OrderedBGWiredOnePointRegistration g B m)
    (μ : Measure OrderedGlobalRationalPath)
    (hConv : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g ((g:ℝ)*ρ/2) true) μ) :
    (∫ X,spin (X ((0,0),orderedWorldlineZeroRational)) ∂μ)=m ρ := by
  let f := fun X : OrderedGlobalRationalPath=>spin (X ((0,0),orderedWorldlineZeroRational))
  have hf : OrderedFiniteRationalObservable f :=
    orderedFiniteRationalObservable_of_queries (fun _ : Unit=>((0,0),orderedWorldlineZeroRational))
      (fun a=>spin (a ()))
  obtain ⟨S,F,hF⟩ := hf
  have H := hConv S F
  rw [←hF] at H
  exact tendsto_nhds_unique H ((hWired.wiredLimit ρ hρ).congr fun R=>
    (hWired.matchFinite ρ hρ R).trans
      (orderedBGFinitePlusRational_origin_eq_ghost R ((g:ℝ)*ρ/2) g hg).symm)

theorem ordered_BG_thermal_plus_origin_eq
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (B : ℝ→ℕ→ℝ) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ)
    (hFields : OrderedBGFieldRegistration (g:ℝ) M m)
    (hWired : OrderedBGWiredOnePointRegistration g B m)
    (μ : Measure OrderedGlobalRationalPath)
    (hConv : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g K true) μ) :
    (∫ X,spin (X ((0,0),orderedWorldlineZeroRational)) ∂μ)=tfimThermalMagnetization K (g:ℝ) := by
  let ρ := 2*K/(g:ℝ)
  have hρ : 0≤ρ := div_nonneg (mul_nonneg (by norm_num) hK) hg.le
  have he : (g:ℝ)*ρ/2=K := by dsimp [ρ]; field_simp [hg.ne']
  have hc : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g ((g:ℝ)*ρ/2) true) μ := by
    simpa only [he] using hConv
  have eq := ordered_BG_registered_magnetization_eq (g:ℝ) ρ hg hρ M m hFields
  rw [he] at eq
  exact (ordered_BG_rational_plus_origin_eq g hg ρ hρ B m hWired μ hc).trans eq.symm

theorem ordered_BG_thermal_plus_origin_positive
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (B : ℝ→ℕ→ℝ) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ)
    (hFields : OrderedBGFieldRegistration (g:ℝ) M m)
    (hWired : OrderedBGWiredOnePointRegistration g B m)
    (hOrder : (orderedBGPositiveSet m).Nonempty)
    (hStrict : tfimThermalCriticalCoupling (g:ℝ)<K)
    (μ : Measure OrderedGlobalRationalPath)
    (hConv : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g K true) μ) :
    0<(∫ X,spin (X ((0,0),orderedWorldlineZeroRational)) ∂μ) := by
  have hOrd : (thermalOrderedSet (g:ℝ)).Nonempty := by
    rw [ordered_BG_thermalOrderedSet_eq (g:ℝ) hg M m hFields]
    obtain ⟨ρ,hρ⟩ := hOrder
    exact ⟨_,ρ,hρ,rfl⟩
  rw [ordered_BG_thermal_plus_origin_eq g hg K hK B M m hFields hWired μ hConv]
  exact (tfimThermal_below_above_threshold hK hg.le hOrd).2 hStrict

theorem ordered_BG_thermal_plus_sparseColumn_positive
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (B : ℝ→ℕ→ℝ) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ)
    (hFields : OrderedBGFieldRegistration (g:ℝ) M m)
    (hWired : OrderedBGWiredOnePointRegistration g B m)
    (hOrder : (orderedBGPositiveSet m).Nonempty)
    (hStrict : tfimThermalCriticalCoupling (g:ℝ)<K)
    (μ : Measure OrderedGlobalRationalPath) [IsFiniteMeasure μ]
    (hConv : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g K true) μ) :
    0<(∫ X,orderedSparsePhysicalColumn orderedCanonicalUnitLeftPath 0 X ∂μ) := by
  rw [orderedLimitPinned_sparseColumnMean_eq_zero 0 true true g hg K μ hConv]
  exact ordered_BG_thermal_plus_origin_positive g hg K hK B M m hFields hWired hOrder hStrict μ hConv

end TFIMCKG
