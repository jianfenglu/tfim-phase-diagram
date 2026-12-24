module
public import TFIMCKG.OrderedFKAmbientPhysicalColorCarrier
public import TFIMCKG.OrderedFKAmbientFinitePlusTrace

/-! Consume the actual moving finite wired hit/erased-pair trace. The
remaining physical convergence refers only to finite trace atoms.
The given limiting wall event must be identified a.e. with the
intrinsic rational unbounded event on the common free/wired law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical Topology NNReal ENNReal

variable {I : Type*}

def orderedFKMovingMaskedTrace (T : OrderedFKColorTrace I) : OrderedFKColorTrace I :=
  (fun i j=>if T.2 i=false ∧ T.2 j=false then T.1 i j else false,T.2)

theorem orderedFKMovingMaskedTrace_allTrue [Fintype I] (ρ : Measure Bool) (T : OrderedFKColorTrace I) :
    orderedFKColorTrace_allTrue ρ (orderedFKMovingMaskedTrace T)=orderedFKColorTrace_allTrue ρ T := by
  unfold orderedFKColorTrace_allTrue
  congr 1
  congr 1
  unfold orderedFKColorTrace_freeLabels orderedFKMovingMaskedTrace
  dsimp only
  apply congrArg Finset.card
  apply Finset.image_congr
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  funext j
  cases hj : T.2 j <;> simp [h,hj]

variable {G : Type*} [MeasurableSpace G]
variable {inside : ℕ→OrderedContinuumFKPoint→OrderedContinuumFKPoint→Set G}
variable {μ : Measure G}

theorem orderedOrdinaryWiredPhase_eq_paint_of_movingMaskedTrace
    [IsProbabilityMeasure μ] (A : OrderedInfiniteFKColorAddresses μ inside)
    (ρ : Measure Bool) [IsProbabilityMeasure ρ]
    (phase : ℕ→Measure OrderedGlobalRationalPath)
    (lim : Measure OrderedGlobalRationalPath) [IsProbabilityMeasure lim]
    (hLim : OrderedMultitimeCylinderConvergence phase lim)
    (τs : (S : Finset OrderedRationalFKPoint)→ℕ→Measure (OrderedFKColorTrace S))
    (hReg : OrderedFKFiniteTraceRegistration phase ρ τs)
    (hm : ∀ p q : OrderedRationalFKPoint,MeasurableSet
      (orderedContinuumFKReached inside (orderedRationalFKPoint_real p) (orderedRationalFKPoint_real q)))
    (hTrace : ∀ (S : Finset OrderedRationalFKPoint) (c : OrderedFKColorTrace S),
      Tendsto (fun n=>((τs S n).map orderedFKMovingMaskedTrace).real {c}) atTop
        (𝓝 ((μ.map (orderedFKMovingMaskedTrace∘orderedInfiniteFKColorTrace
          (inside:=inside) (orderedFKRationalObservation S))).real {c}))) :
    lim=orderedInfiniteFKRationalPaintLaw A ρ := by
  apply orderedPositiveRationalCylinders_ext
  intro S
  let T := orderedInfiniteFKColorTrace (inside:=inside) (orderedFKRationalObservation S)
  have hT : Measurable T :=
    orderedInfiniteFKColorTrace_measurable A (orderedFKRationalObservation S) (fun i j=>hm i.val j.val)
  have hMask : Measurable (orderedFKMovingMaskedTrace (I:=S)) := measurable_of_countable _
  let _ (n : ℕ) : IsProbabilityMeasure (τs S n) := hReg.finite_probability S n
  let _ (n : ℕ) : IsProbabilityMeasure ((τs S n).map orderedFKMovingMaskedTrace) :=
    (Measure.isProbabilityMeasure_map_iff hMask.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (μ.map (orderedFKMovingMaskedTrace∘T)) :=
    (Measure.isProbabilityMeasure_map_iff (hMask.comp hT).aemeasurable).mpr inferInstance
  have HK := orderedFKColorTrace_allTrue_tendsto ρ
    (fun n=>(τs S n).map orderedFKMovingMaskedTrace) (μ.map (orderedFKMovingMaskedTrace∘T)) (hTrace S)
  have hK : Measurable (orderedFKColorTrace_allTrue ρ (I:=S)) := measurable_of_countable _
  have hFn (n : ℕ) :
      (∫ c,orderedFKColorTrace_allTrue ρ c ∂(τs S n).map orderedFKMovingMaskedTrace) =
      ∫ c,orderedFKColorTrace_allTrue ρ c ∂τs S n := by
    rw [integral_map hMask.aemeasurable hK.aestronglyMeasurable]
    simp only [orderedFKMovingMaskedTrace_allTrue]
  rw [integral_map (hMask.comp hT).aemeasurable hK.aestronglyMeasurable] at HK
  simp only [Function.comp_apply,orderedFKMovingMaskedTrace_allTrue] at HK
  have hTarget := orderedInfiniteFKRationalPaintLaw_allTrue A ρ S
  change (orderedInfiniteFKRationalPaintLaw A ρ).real (orderedPositiveRationalCylinder S) =
    ∫ x,orderedFKColorTrace_allTrue ρ (T x) ∂μ at hTarget
  rw [←hTarget] at HK
  exact tendsto_nhds_unique (orderedPositiveRationalCylinder_tendsto phase lim hLim S)
    (HK.congr' ((hReg.allTrue_eq S).mono (fun n hn=>(hFn n).trans hn.symm)))


def orderedFKAmbientWallMaskedTrace
    (H : OrderedRationalFKPoint→Set OrderedFKAmbientDyadicCode)
    (S : Finset OrderedRationalFKPoint)
    (C : OrderedFKAmbientDyadicCode) : OrderedFKColorTrace S :=
  orderedFKMovingMaskedTrace
    ((orderedFKAmbientInfiniteFreeTrace S C).1,fun i=>if C∈H i.val then true else false)

def OrderedFKAmbientMovingWiredTraceRegistration
    (v : ℝ) (hv : 0≤v) (g : ℝ≥0) (hg : 0<(g:ℝ))
    (μ : Measure OrderedFKAmbientDyadicCode)
    (H : OrderedRationalFKPoint→Set OrderedFKAmbientDyadicCode) : Prop :=
  ∀ (S : Finset OrderedRationalFKPoint) (c : OrderedFKColorTrace S),
    Tendsto (fun R=>((orderedFKAmbientFinitePlusTraceLaw v hv g hg S R).map
       orderedFKMovingMaskedTrace).real {c}) atTop
      (𝓝 ((μ.map (orderedFKAmbientWallMaskedTrace H S)).real {c}))

theorem orderedFKAmbientMaskedTrace_eq_regularized_ae
    (μ : Measure OrderedFKAmbientDyadicCode)
    (G : Set OrderedFKAmbientDyadicCode)
    (hG : ∀ᵐ C ∂μ,C∈G) (hSimple : ∀ C∈G,OrderedFKAmbientSimpleDecoded C)
    (H : OrderedRationalFKPoint→Set OrderedFKAmbientDyadicCode)
    (hFlag : ∀ p,H p=ᵐ[μ]orderedRationalFKUnbounded orderedFKAmbientInsideConnection
      (orderedRationalFKPoint_real p)) (S : Finset OrderedRationalFKPoint) :
    orderedFKAmbientWallMaskedTrace H S=ᵐ[μ]
      (orderedFKMovingMaskedTrace∘orderedInfiniteFKColorTrace
          (inside:=orderedFKAmbientRegularizedInside G) (orderedFKRationalObservation S)) := by
  have hF (i : S) := hFlag i.val
  filter_upwards [hG,ae_all_iff.mpr hF] with C hC hflags
  apply congrArg orderedFKMovingMaskedTrace
  apply Prod.ext
  · funext i j
    let p := orderedFKRationalObservation S i
    let q := orderedFKRationalObservation S j
    change (if C∈orderedContinuumFKReached orderedFKAmbientInsideConnection p q then true else false)=
      (if C∈orderedContinuumFKReached (orderedFKAmbientRegularizedInside G) p q then true else false)
    exact if_congr (orderedFKAmbientRegularizedReached_good G hC p q).symm rfl rfl
  · funext i
    have he := orderedRationalFKUnbounded_mem_iff orderedFKAmbientInsideConnection
      (orderedFKAmbientReached_equivalence C)
      (orderedFKAmbientSameSiteRational_of_simpleDecoded C (hSimple C hC))
      (orderedFKRationalObservation S i)
    let p := orderedFKRationalObservation S i
    change (if C∈H i.val then true else false)=
      (if C∈orderedContinuumFKUnbounded (orderedFKAmbientRegularizedInside G) p then true else false)
    have h := (Iff.of_eq (hflags i)).trans he
    exact if_congr (h.trans (orderedFKAmbientRegularizedUnbounded_good G hC p).symm) rfl rfl

theorem orderedFKAmbientPinnedPlus_eq_regularized_paint
    (v : ℝ) (hv : 0≤v) (g : ℝ≥0) (hg : 0<(g:ℝ))
    (μ : Measure OrderedFKAmbientDyadicCode) [IsProbabilityMeasure μ]
    (G : Set OrderedFKAmbientDyadicCode) (hG : MeasurableSet G)
    (hFull : ∀ᵐ C ∂μ,C∈G) (hSimple : ∀ C∈G,OrderedFKAmbientSimpleDecoded C)
    (A : OrderedInfiniteFKColorAddresses μ (orderedFKAmbientRegularizedInside G))
    (H : OrderedRationalFKPoint→Set OrderedFKAmbientDyadicCode)
    (hFlag : ∀ p,H p=ᵐ[μ]orderedRationalFKUnbounded orderedFKAmbientInsideConnection
      (orderedRationalFKPoint_real p))
    (hTrace : OrderedFKAmbientMovingWiredTraceRegistration v hv g hg μ H)
    (μp : Measure OrderedGlobalRationalPath) [IsProbabilityMeasure μp]
    (hP : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R (.pin true) g v true) μp) :
    μp=orderedInfiniteFKRationalPaintLaw A (Measure.dirac true) := by
  apply orderedOrdinaryWiredPhase_eq_paint_of_movingMaskedTrace A (Measure.dirac true) _ μp hP
    (orderedFKAmbientFinitePlusTraceLaw v hv g hg)
    (orderedFKAmbientFinitePlusTraceLaw_registered v hv g hg)
  · intro p q
    exact MeasurableSet.iUnion (fun R=>orderedFKAmbientRegularizedInside_measurable G hG R _ _)
  · intro S c
    have he : μ.map (orderedFKAmbientWallMaskedTrace H S) =
        μ.map (orderedFKMovingMaskedTrace∘orderedInfiniteFKColorTrace
          (inside:=orderedFKAmbientRegularizedInside G) (orderedFKRationalObservation S)) :=
      Measure.map_congr (orderedFKAmbientMaskedTrace_eq_regularized_ae μ G
        hFull hSimple H hFlag S)
    rw [←he]
    exact hTrace S c

theorem orderedFKFairBit_map_not : orderedFKFairBitLaw.map Bool.not=orderedFKFairBitLaw := by
  have hm : Measurable Bool.not := measurable_of_countable _
  unfold orderedFKFairBitLaw
  rw [Measure.map_add _ _ hm,Measure.map_smul _ hm.aemeasurable,Measure.map_smul _ hm.aemeasurable]
  simpa [Measure.map_dirac' hm] using
    add_comm ((1/2:ℝ≥0∞) • Measure.dirac false) ((1/2:ℝ≥0∞) • Measure.dirac true)

theorem orderedFKFairColorTape_map_not :
    orderedFKFairColorTape.map (fun t : ℕ→Bool=>fun j=> !(t j))=orderedFKFairColorTape := by
  unfold orderedFKFairColorTape
  rw [Measure.infinitePi_map_pi (fun _ : ℕ=>orderedFKFairBitLaw)
    (fun _=>measurable_of_countable Bool.not)]
  simp only [orderedFKFairBit_map_not]

theorem orderedInfiniteFKRationalPaintLaw_plus_flip
    {G : Type} [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
    {inside : ℕ→OrderedContinuumFKPoint→OrderedContinuumFKPoint→Set G}
    (A : OrderedInfiniteFKColorAddresses μ inside) :
    (orderedInfiniteFKRationalPaintLaw A (Measure.dirac true)).map orderedRationalGlobalSpinFlip=
      orderedInfiniteFKRationalPaintLaw A (Measure.dirac false) := by
  let t := fun x : ℕ→Bool=>fun j=> !(x j)
  let F (b : Bool) := fun z : G×(ℕ→Bool)=>
    orderedInfiniteFKRationalRead (orderedInfiniteFKPaint inside A.address (z,b))
  have ht : Measurable t := Measurable.of_eval fun i=>
    (measurable_of_countable Bool.not).comp (measurable_pi_apply i)
  have hm (b : Bool) : Measurable (F b) :=
    (orderedInfiniteFKRationalRead_measurable.comp (orderedInfiniteFKPaint_measurable A)).comp
      measurable_prodMk_right
  have he : (μ.prod orderedFKFairColorTape).map (Prod.map id t)=μ.prod orderedFKFairColorTape := by
    rw [←Measure.map_prod_map μ orderedFKFairColorTape measurable_id ht,Measure.map_id,
      orderedFKFairColorTape_map_not]
  rw [orderedInfiniteFKRationalPaintLaw_fixed,orderedInfiniteFKRationalPaintLaw_fixed]
  change ((μ.prod orderedFKFairColorTape).map (F true)).map orderedRationalGlobalSpinFlip=
    (μ.prod orderedFKFairColorTape).map (F false)
  rw [Measure.map_map orderedRationalGlobalSpinFlip_measurable (hm true)]
  calc
    _ = (μ.prod orderedFKFairColorTape).map (F false ∘ Prod.map id t) := by
      congr 1
      funext z p
      unfold F orderedRationalGlobalSpinFlip orderedInfiniteFKRationalRead orderedInfiniteFKPaint
      by_cases h : z.1∈orderedContinuumFKUnbounded inside (orderedRationalFKPoint_real p)
      · simp [h,Function.comp_apply]
      · simp [h,t,Function.comp_apply]
    _ = ((μ.prod orderedFKFairColorTape).map (Prod.map id t)).map (F false) :=
      (Measure.map_map (hm false) (measurable_id.prodMap ht)).symm
    _ = _ := congrArg (Measure.map (F false)) he

end TFIMCKG
