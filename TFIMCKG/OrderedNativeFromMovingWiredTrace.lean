module
public import TFIMCKG.OrderedFKAmbientWiredPaintConsumer
public import TFIMCKG.OrderedFKAmbientReachedStationary
public import TFIMCKG.OrderedNativeFromBGWiredPlus

/-! Native paired ordered Gaussian CKG endpoint from the moving
wired trace at a single intermediate coupling. Canonical pin/free
spin limits, the entire finite ES registration, both pinned colors,
and the actual native axial seed are constructed, not assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical NNReal ENNReal Topology

theorem orderedFKAmbientFree_eq_regularized_paint
    (v : ℝ) (hv : 0≤v) (g : ℝ≥0) (hg : 0<(g:ℝ))
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence
      (fun R=>orderedFKAmbientFreeDyadicLaw R v hv (g:ℝ) hg) μ)
    (hSupp : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (G : Set OrderedFKAmbientDyadicCode) (hG : MeasurableSet G)
    (hFull : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),C∈G)
    (A : OrderedInfiniteFKColorAddresses (μ:Measure OrderedFKAmbientDyadicCode)
      (orderedFKAmbientRegularizedInside G))
    (μf : ProbabilityMeasure OrderedGlobalRationalPath)
    (hF : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R .free g v false) μf)
    (hEquiv : ∀ C,OrderedFKReachedEquivalence (orderedFKAmbientRegularizedInside G) C) :
    (μf:Measure OrderedGlobalRationalPath)=orderedInfiniteFKRationalPaintLaw A orderedFKFairBitLaw := by
  apply orderedOrdinaryFreePhase_eq_infiniteFKRationalPaintLaw A _ μf hF
    (orderedFKAmbientFiniteFreeTraceLaw v (g:ℝ) hv hg) (orderedFKAmbientFreeTraceLaw_registered g hg v hv)
  · intro p q
    exact MeasurableSet.iUnion (fun R=>orderedFKAmbientRegularizedInside_measurable G hG R _ _)
  · exact ae_of_all _ hEquiv
  · intro S c
    have he : (orderedFKAmbientInfiniteFreeTrace S)=ᵐ[(μ:Measure OrderedFKAmbientDyadicCode)]
        (fun w=>((orderedInfiniteFKColorTrace
          (inside:=orderedFKAmbientRegularizedInside G) (orderedFKRationalObservation S) w).1,fun _=>false)) := by
      filter_upwards [hFull] with C hC
      apply Prod.ext
      · funext i j
        let p := orderedFKRationalObservation S i
        let q := orderedFKRationalObservation S j
        change (if C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q then true else false)=
          (if C∈orderedContinuumFKReached (orderedFKAmbientRegularizedInside G) p q then true else false)
        exact if_congr (orderedFKAmbientRegularizedReached_good G hC p q).symm rfl rfl
      · rfl
    rw [←Measure.map_congr he]
    exact orderedFKAmbientFreeTraceLaw_atom_tendsto v (g:ℝ) hv hg μ hμ hSupp S c

theorem tfim_CKG_both_exponential_from_native_movingWiredTrace
    [∀ r i : ℕ,MeasurableSingletonClass (OrderedCenteredSplitSite r (r+i+1))]
    [∀ n h i : ℕ,MeasurableSingletonClass (OrderedHardRectSplitSite n h (orderedHardRectAmbientRadius n h i))]
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (K u v a : ℝ) (g : ℝ≥0) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<(g:ℝ))
    (hStrictU : tfimThermalCriticalCoupling (g:ℝ)<u) (ha : 0<a)
    (B : ℝ→ℕ→ℝ) (M : ℝ→ℝ→ℝ) (m : ℝ→ℝ)
    (hFields : OrderedBGFieldRegistration (g:ℝ) M m)
    (hWired : OrderedBGWiredOnePointRegistration g B m)
    (hOrder : (orderedBGPositiveSet m).Nonempty)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence
      (fun R=>orderedFKAmbientFreeDyadicLaw R v (hu.trans huv.le) (g:ℝ) hg) μ)
    (hDensity : a≤(μ:Measure OrderedFKAmbientDyadicCode).real
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection (orderedContinuumFKSeam 0)))
    (hUnique : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),∀ p q,
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p →
      C∈orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q →
      C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q)
    (H : OrderedRationalFKPoint→Set OrderedFKAmbientDyadicCode)
    (hFlag : ∀ p,H p=ᵐ[(μ:Measure OrderedFKAmbientDyadicCode)]
      orderedRationalFKUnbounded orderedFKAmbientInsideConnection (orderedRationalFKPoint_real p))
    (hTrace : OrderedFKAmbientMovingWiredTraceRegistration v (hu.trans huv.le) g hg μ H)
    (hGHS : OrderedFiniteFerromagneticIsingGHS) :
    OrderedGaussianExponentialSlowdown .periodic K (g:ℝ) ∧
      OrderedGaussianExponentialSlowdown .free K (g:ℝ) := by
  let hv : 0≤v := hu.trans huv.le
  let ν : Measure OrderedFKAmbientDyadicCode := μ
  obtain ⟨ν',hν',hSupp'⟩ := orderedFKAmbientFreeDyadic_simpleDecoded_exists v (g:ℝ) hv hg
  have he : (ν':Measure OrderedFKAmbientDyadicCode)=ν :=
    orderedMultitimeCylinder_unique _ _ _ hν' hμ
  have hSupp : ∀ᵐ C ∂ν,OrderedFKAmbientSimpleDecoded C := he ▸ hSupp'
  obtain ⟨G,hG,hSimple,hFull,hFinite⟩ :=
    orderedFKAmbientCommonSimpleCarrier_exists v (g:ℝ) hv hg ν hSupp
  let F0 := orderedFKAmbientInfiniteFreeAxialFK v (g:ℝ) a hv hg μ hμ hSupp hDensity
    (orderedFKAmbientFree_unbounded_axial_stationarity v (g:ℝ) hv hg μ hμ hSupp) hUnique
  let F := orderedFKAmbientRegularizeAxialFK v (g:ℝ) a hv hg ν F0 rfl G hFull
    (fun r N=>hFinite (r+N))
  let A : OrderedInfiniteFKColorAddresses ν (orderedFKAmbientRegularizedInside G) :=
    orderedInfiniteFKColorAddresses_of_rational (orderedFKAmbientRegularizedInside G)
      (fun R p j=>orderedFKAmbientRegularizedInside_measurable G hG R p _) ν
      (orderedFKAmbientRegularizedGeometry G hSimple) F.uniqueness
  obtain ⟨μu,hU⟩ := orderedAmbientPinned_plus_rationalPhase_exists g hg u hu
  obtain ⟨μp,μm,hP,hM,hFlip⟩ := orderedAmbientPinned_signed_rationalPhases_exist g hg v hv
  obtain ⟨μf,hF⟩ := orderedAmbientFree_rationalPhase_exists g hg v hv
  have hfc := orderedFKAmbientFree_eq_regularized_paint v hv g hg μ hμ hSupp G hG hFull A μf hF
    (fun C=>(orderedFKAmbientRegularizedGeometry G hSimple C).1)
  have hpc : (μp:Measure OrderedGlobalRationalPath)=
      orderedInfiniteFKRationalPaintLaw A (Measure.dirac true) :=
    orderedFKAmbientPinnedPlus_eq_regularized_paint v hv g hg ν G hG hFull hSimple A H hFlag
      hTrace μp hP
  have hmc : (μm:Measure OrderedGlobalRationalPath)=
      orderedInfiniteFKRationalPaintLaw A (Measure.dirac false) := by
    rw [←hFlip,hpc]
    exact orderedInfiniteFKRationalPaintLaw_plus_flip A
  exact tfim_CKG_both_exponential_from_BG_wired_onePoint_and_rationalPhaseZeroLaws
    K u v a g hu huv hvK hg hStrictU ha B M m hFields hWired hOrder μu hU
    ν F ν rfl A orderedInfiniteFKRationalRead orderedInfiniteFKRationalRead_measurable μf μp μm
    hfc (hpc.trans (orderedInfiniteFKRationalPaintLaw_fixed A true))
    (hmc.trans (orderedInfiniteFKRationalPaintLaw_fixed A false)) hGHS hP hM hF

end TFIMCKG
