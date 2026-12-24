module
public import TFIMCKG.OrderedFKAmbientHaloToMovingWiredRegistration
public import TFIMCKG.OrderedWiredPaintOnePointDensity
public import TFIMCKG.OrderedNativeFromMovingWiredTrace
public import TFIMCKG.OrderedNativeFromBGNonexceptional
public import TFIMCKG.OrderedFKAmbientFiniteShellCalibration

/-! Select a single favorable intermediate coupling in BG's raw units.
Both native finite law families converge to the same actual indexed
law there. The positive free FK density follows from the registered
plus origin; the strict ordered terminal needs no separate phase mix,
axial pair floor, or a second FK law at the target coupling. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical NNReal ENNReal Topology

theorem orderedFKAmbientNativeDecoded_of_limit
    (v g : ℝ) (hv : 0≤v) (hg : 0<g)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence
      (fun R=>orderedFKAmbientFreeDyadicLaw R v hv g hg) μ) :
    ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C := by
  obtain ⟨ν,hν,h⟩ := orderedFKAmbientFreeDyadic_simpleDecoded_exists v g hv hg
  have he : (ν:Measure OrderedFKAmbientDyadicCode)=(μ:Measure OrderedFKAmbientDyadicCode) :=
    orderedMultitimeCylinder_unique _ _ _ hν hμ
  exact he ▸ h

theorem orderedFKAmbientNativeOriginDensity_eq_plus
    (v : ℝ) (hv : 0≤v) (g : ℝ≥0) (hg : 0<(g:ℝ))
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hSupp : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (hUnique : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),∀ p q,
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p →
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q →
      C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q)
    (hTrace : OrderedFKAmbientMovingWiredTraceRegistration v hv g hg μ
      (fun p=>orderedRationalFKUnbounded orderedFKAmbientInsideConnection (orderedRationalFKPoint_real p)))
    (μp : ProbabilityMeasure OrderedGlobalRationalPath)
    (hP : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g v true) μp) :
    (μ:Measure OrderedFKAmbientDyadicCode).real
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedContinuumFKSeam 0)) =
      ∫ w,spin (w ((0,0),orderedWorldlineZeroRational)) ∂(μp:Measure OrderedGlobalRationalPath) := by
  let ν : Measure OrderedFKAmbientDyadicCode := μ
  let H (p : OrderedRationalFKPoint) :=
    orderedRationalFKUnbounded orderedFKAmbientInsideConnection (orderedRationalFKPoint_real p)
  obtain ⟨G,hG,hSimple,hFull,_⟩ :=
    orderedFKAmbientCommonSimpleCarrier_exists v (g:ℝ) hv hg ν hSupp
  have hUniq : ∀ᵐ C ∂ν,∀ p q,
      C∈orderedContinuumFKUnbounded (orderedFKAmbientRegularizedInside G) p →
      C∈orderedContinuumFKUnbounded (orderedFKAmbientRegularizedInside G) q →
      C∈orderedContinuumFKReached (orderedFKAmbientRegularizedInside G) p q := by
    filter_upwards [hFull,hUnique] with C hC hU p q hp hq
    exact (orderedFKAmbientRegularizedReached_good G hC p q).mpr
      (hU p q ((orderedFKAmbientRegularizedUnbounded_good G hC p).mp hp)
        ((orderedFKAmbientRegularizedUnbounded_good G hC q).mp hq))
  let A := orderedInfiniteFKColorAddresses_of_rational (orderedFKAmbientRegularizedInside G)
    (fun R p j=>orderedFKAmbientRegularizedInside_measurable G hG R p _) ν
    (orderedFKAmbientRegularizedGeometry G hSimple) hUniq
  have hColor := orderedFKAmbientPinnedPlus_eq_regularized_paint v hv g hg ν G hG hFull hSimple A H
    (fun _=>Filter.EventuallyEq.rfl) hTrace μp hP
  let p : OrderedRationalFKPoint := ((0,0),orderedWorldlineZeroRational)
  have hp : orderedRationalFKPoint_real p=orderedContinuumFKSeam 0 := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      norm_num [p,orderedRationalFKPoint_real,orderedWorldlineZeroRational,orderedContinuumFKSeam]
  have hMean := orderedInfiniteFKRationalPaintLaw_plus_mean_eq_density A
    (ae_of_all _ (fun C=>(orderedFKAmbientRegularizedGeometry G hSimple C).1)) p
  have hU : orderedContinuumFKUnbounded (orderedFKAmbientRegularizedInside G)
      (orderedRationalFKPoint_real p)=ᵐ[ν]
        orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedContinuumFKSeam 0) := by
    rw [hp]
    filter_upwards [hFull] with C hC
    exact propext (orderedFKAmbientRegularizedUnbounded_good G hC _)
  change _ = ∫ w,spin (w p) ∂(μp:Measure OrderedGlobalRationalPath)
  rw [hColor,hMean,measureReal_congr hU]

theorem tfim_CKG_both_exponential_from_native_commonBG_shell
    [∀ r i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    [∀ n h i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (K u v : ℝ) (g : ℝ≥0) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<(g:ℝ))
    (hStrictU : tfimThermalCriticalCoupling (g:ℝ)<u)
    (B : ℝ→ℕ→ℝ) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ)
    (hFields : OrderedBGFieldRegistration (g:ℝ) M m)
    (hWired : OrderedBGWiredOnePointRegistration g B m)
    (hOrder : (orderedBGPositiveSet m).Nonempty)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hFree : OrderedMultitimeCylinderConvergence
      (fun R=>orderedFKAmbientFreeDyadicLaw R v (hu.trans huv.le) (g:ℝ) hg) μ)
    (hCommon : OrderedBGWiredDyadicPhysicalInput v (hu.trans huv.le) (g:ℝ) hg μ)
    (hUnique : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),∀ p q,
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p →
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q →
      C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q)
    (hCalib : OrderedFKAmbientFiniteMaskedShellCalibration v (hu.trans huv.le) g hg)
    (hGHS : OrderedFiniteFerromagneticIsingGHS) :
    OrderedGaussianExponentialSlowdown .periodic K (g:ℝ) ∧
      OrderedGaussianExponentialSlowdown .free K (g:ℝ) := by
  let hv : 0≤v := hu.trans huv.le
  let H (p : OrderedRationalFKPoint) :=
    orderedRationalFKUnbounded orderedFKAmbientInsideConnection (orderedRationalFKPoint_real p)
  have hSupp := orderedFKAmbientNativeDecoded_of_limit v (g:ℝ) hv hg μ hFree
  have hTrace := orderedFKAmbientMovingWiredTrace_from_nativeShell v hv g hg μ hCommon hSupp hUnique hCalib
  obtain ⟨μp,hP⟩ := orderedAmbientPinned_plus_rationalPhase_exists g hg v hv
  let a := tfimThermalMagnetization v (g:ℝ)
  have hMean : (∫ w,spin (w ((0,0),orderedWorldlineZeroRational))
      ∂(μp:Measure OrderedGlobalRationalPath))=a :=
    ordered_BG_thermal_plus_origin_eq g hg v hv B M m hFields hWired μp hP
  have hA : 0<a := by
    rw [←hMean]
    exact ordered_BG_thermal_plus_origin_positive g hg v hv B M m hFields hWired hOrder
      (hStrictU.trans huv) μp hP
  have hDen := (orderedFKAmbientNativeOriginDensity_eq_plus v hv g hg μ hSupp hUnique hTrace μp hP).trans hMean
  exact tfim_CKG_both_exponential_from_native_movingWiredTrace K u v a g hu huv hvK hg hStrictU hA
    B M m hFields hWired hOrder μ hFree hDen.ge hUnique H
    (fun _=>Filter.EventuallyEq.rfl) hTrace hGHS

/-- Actual native registration of the BG laws at a finite-temperature
nonexceptional raw ratio. This does not separately assert plus paint,
phase mixture, a lower density, or any moving event convergence. -/
structure OrderedBGNativeDyadicComparison
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (v : ℝ) (hv : 0≤v)
    (free wired : ProbabilityMeasure OrderedFKAmbientDyadicCode) : Prop where
  freeLimit : OrderedMultitimeCylinderConvergence
    (fun R=>orderedFKAmbientFreeDyadicLaw R v hv (g:ℝ) hg) free
  wiredLimit : OrderedBGWiredDyadicPhysicalInput v hv (g:ℝ) hg wired
  uniqueness : ∀ᵐ C ∂(free:Measure OrderedFKAmbientDyadicCode),∀ p q,
    C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p →
    C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q →
    C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q

theorem tfim_CKG_both_exponential_from_BG_native_nonexceptional_shell
    [∀ r i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    [∀ n h i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (K : ℝ) (g : ℝ≥0) (hg : 0<(g:ℝ)) (hOrdered : tfimThermalCriticalCoupling (g:ℝ)<K)
    (B : ℝ→ℕ→ℝ) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ)
    (hFields : OrderedBGFieldRegistration (g:ℝ) M m)
    (hWired : OrderedBGWiredOnePointRegistration g B m)
    (hOrder : (orderedBGPositiveSet m).Nonempty)
    (exceptional : Set ℝ) (free wired : ℝ→ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hAgree : OrderedBGCountableAgreement
      (fun ρ=>(free ρ:Measure OrderedFKAmbientDyadicCode))
      (fun ρ=>(wired ρ:Measure OrderedFKAmbientDyadicCode)) exceptional)
    (hRegister : ∀ v : ℝ,tfimThermalCriticalCoupling (g:ℝ)<v → v<K →
      ∀ hv : 0≤v,orderedBGRawRatio (g:ℝ) v∉exceptional →
        OrderedBGNativeDyadicComparison g hg v hv
          (free (orderedBGRawRatio (g:ℝ) v)) (wired (orderedBGRawRatio (g:ℝ) v)))
    (hGHS : OrderedFiniteFerromagneticIsingGHS) :
    OrderedGaussianExponentialSlowdown .periodic K (g:ℝ) ∧
      OrderedGaussianExponentialSlowdown .free K (g:ℝ) := by
  obtain ⟨u,v,hcu,huv,hvK,hvE⟩ := ordered_BG_exists_two_strict_couplings
    (g:ℝ) K hg hOrdered exceptional hAgree.countable
  have hOrd : (thermalOrderedSet (g:ℝ)).Nonempty := by
    rw [ordered_BG_thermalOrderedSet_eq (g:ℝ) hg M m hFields]
    obtain ⟨ρ,hρ⟩ := hOrder
    exact ⟨_,ρ,hρ,rfl⟩
  have hc0 : 0≤tfimThermalCriticalCoupling (g:ℝ) := le_csInf hOrd (fun _ h=>h.1)
  have hu : 0≤u := hc0.trans hcu.le
  have hv : 0≤v := hu.trans huv.le
  let ρ := orderedBGRawRatio (g:ℝ) v
  have hρ : 0≤ρ := div_nonneg (mul_nonneg (by norm_num) hv) hg.le
  let F := free ρ
  let W := wired ρ
  have he : F=W := Subtype.ext (hAgree.agreement ρ hρ hvE)
  have hR : OrderedBGNativeDyadicComparison g hg v hv F W :=
    hRegister v (hcu.trans huv) hvK hv hvE
  have hBW : OrderedBGWiredDyadicPhysicalInput v hv (g:ℝ) hg F := he.symm ▸ hR.wiredLimit
  have hCalib : OrderedFKAmbientFiniteMaskedShellCalibration v hv g hg :=
    orderedFKAmbientFiniteMaskedShellCalibration_verified v hv g hg
  exact tfim_CKG_both_exponential_from_native_commonBG_shell K u v g hu huv hvK.le hg hcu
    B M m hFields hWired hOrder F hR.freeLimit hBW hR.uniqueness hCalib hGHS

end TFIMCKG
