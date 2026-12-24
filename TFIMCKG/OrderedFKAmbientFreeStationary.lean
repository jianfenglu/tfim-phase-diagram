module
public import TFIMCKG.OrderedFKAmbientSpatialShift
public import TFIMCKG.OrderedFKAmbientFiniteTestMonotone

/-! Stationarity of the actual common native free code law. The
finite comparison moves a whole smaller physical rectangle and every
tag; it is reversed in the thermodynamic limit with the opposite
shift. No translation assumption on equilibrium is imported. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical Topology

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton
variable {I : Type}

theorem orderedFKAmbientFreeFiniteTest_translate [Fintype I]
    (r : ℕ) (c : ℤ×ℤ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (q : I→OrderedFKDyadicIndex OrderedFKAmbientTag)
    (hFit : ∀ i,∃ z,orderedFKCenteredTag r z=(q i).1)
    (F : (I→Bool)→ℝ) (hF : ∀ a,F a∈Icc (0:ℝ) 1) (hFM : Monotone F) :
    (∫ C,F (fun i=>C (q i)) ∂orderedFKAmbientFreeDyadicLaw r K hK g hg)≤
      ∫ C,F (fun i=>C (orderedFKAmbientIndexShift c (q i)))
        ∂orderedFKAmbientFreeDyadicLaw (r+orderedFKShiftMargin c) K hK g hg := by
  let R := r+orderedFKShiftMargin c
  obtain ⟨dx,dy,fit,hc⟩ := orderedFKDisplacedFit_shift r c
  let ev := orderedFKCenteredSiteEmbedding fit
  let ee := orderedFKCenteredBondEmbedding fit
  let z (i : I) := Classical.choose (hFit i)
  have hz (i : I) : orderedFKCenteredTag r (z i)=(q i).1 := Classical.choose_spec (hFit i)
  let w (i : I) := ee.sumMap ev (z i)
  have hw (i : I) : orderedFKCenteredTag R (w i)=(orderedFKAmbientIndexShift c (q i)).1 := by
    rw [show w i=(orderedFKCenteredBondEmbedding fit).sumMap
      (orderedFKCenteredSiteEmbedding fit) (z i) from rfl,orderedFKDisplacedEmbedding_tagShift fit c hc,hz]
    rfl
  rw [orderedFKAmbientDyadicFiniteTest_integral_read r K hK g hg q F z hz,
    orderedFKAmbientDyadicFiniteTest_integral_read R K hK g hg
      (fun i=>orderedFKAmbientIndexShift c (q i)) F w hw]
  exact orderedFKDyadicTestPhysical_embedding ev ee orderedRectBondSrc orderedRectBondDst
    orderedRectBondSrc orderedRectBondDst (orderedFKCenteredEmbedding_incidence fit)
    (fun _=>K) (fun _=>K) (fun _=>rfl) (fun _=>hK) g hg (fun i=>(z i,(q i).2)) F hF hFM

theorem orderedFKAmbientFreeLimitIntegral_shift_le [Fintype I]
    (c : ℤ×ℤ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (q : I→OrderedFKDyadicIndex OrderedFKAmbientTag) (F : (I→Bool)→ℝ)
    (hF : ∀ a,F a∈Icc (0:ℝ) 1) (hFM : Monotone F) :
    (∫ C,F (fun i=>C (q i)) ∂(μ:Measure OrderedFKAmbientDyadicCode))≤
      ∫ C,F (fun i=>C (orderedFKAmbientIndexShift c (q i))) ∂(μ:Measure OrderedFKAmbientDyadicCode) := by
  let law (R : ℕ) := orderedFKAmbientFreeDyadicLaw R K hK g hg
  have hL := orderedFKAmbientDyadicFiniteTest_integral_limit law μ hμ q F
  have hR := orderedFKAmbientDyadicFiniteTest_integral_limit law μ hμ (orderedFKAmbientIndexShift c∘q) F
  have hShift : Tendsto (fun n : ℕ=>n+orderedFKShiftMargin c) atTop atTop := by
    apply tendsto_atTop.2
    intro d
    filter_upwards [eventually_ge_atTop d] with n hn
    exact hn.trans (Nat.le_add_right _ _)
  refine le_of_tendsto_of_tendsto hL (hR.comp hShift) ?_
  have hFit : ∀ᶠ n : ℕ in atTop,∀ i : I,∃ z,orderedFKCenteredTag n z=(q i).1 :=
    eventually_all.mpr (fun i=>orderedFKAmbientTag_eventually_fits (q i).1)
  exact hFit.mono (fun n hn=>orderedFKAmbientFreeFiniteTest_translate n c K g hK hg q hn F hF hFM)

theorem orderedFKAmbientFreeLimitIntegral_shift [Fintype I]
    (c : ℤ×ℤ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (q : I→OrderedFKDyadicIndex OrderedFKAmbientTag) (F : (I→Bool)→ℝ)
    (hF : ∀ a,F a∈Icc (0:ℝ) 1) (hFM : Monotone F) :
    (∫ C,F (fun i=>C (q i)) ∂(μ:Measure OrderedFKAmbientDyadicCode))=
      ∫ C,F (fun i=>C (orderedFKAmbientIndexShift c (q i))) ∂(μ:Measure OrderedFKAmbientDyadicCode) := by
  apply le_antisymm (orderedFKAmbientFreeLimitIntegral_shift_le c K g hK hg μ hμ q F hF hFM)
  have h := orderedFKAmbientFreeLimitIntegral_shift_le (-c) K g hK hg μ hμ
    (orderedFKAmbientIndexShift c∘q) F hF hFM
  simpa only [Function.comp_apply,orderedFKAmbientIndexShift_neg] using h

theorem orderedFKAmbientFreeLimit_map_codeShift
    (c : ℤ×ℤ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ) :
    (μ:Measure OrderedFKAmbientDyadicCode).map (orderedFKAmbientCodeShift c)=μ := by
  let ν : Measure OrderedFKAmbientDyadicCode := μ
  let T := orderedFKAmbientCodeShift c
  have hT : Measurable T := orderedFKAmbientCodeShift_measurable c
  letI : IsProbabilityMeasure (ν.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  apply orderedPositiveRationalCylinders_ext
  intro S
  let D := orderedPositiveRationalCylinder S
  let F (b : S→Bool) := if ∀ j,b j=true then (1:ℝ) else 0
  have hD : MeasurableSet D := orderedPositiveRationalCylinder_measurable S
  have hG : Measurable (D.indicator (1 : OrderedFKAmbientDyadicCode→ℝ)) :=
    measurable_const.indicator hD
  have hOne (b : S→Bool) (h : ∀ j,b j=true) : F b=1 := if_pos h
  have hZero (b : S→Bool) (h : ¬∀ j,b j=true) : F b=0 := if_neg h
  have hF (b : S→Bool) : F b∈Icc (0:ℝ) 1 := by
    by_cases h : ∀ j,b j=true
    · rw [hOne b h]
      norm_num
    · rw [hZero b h]
      norm_num
  have hFM : Monotone F := by
    intro a b hab
    by_cases ha : ∀ j,a j=true
    · have hb (j : S) : b j=true := by
        have h := hab j
        rw [ha j] at h
        cases he : b j
        · rw [he] at h
          exact False.elim ((by decide : ¬((true:Bool)≤false)) h)
        · rfl
      rw [hOne a ha,hOne b hb]
    · rw [hZero a ha]
      exact (hF b).1
  have he (C : OrderedFKAmbientDyadicCode) :
      D.indicator 1 C = F (fun i=>C i.val) := by
    have h : C∈D ↔ ∀ i : S,C i.val=true :=
      ⟨fun h i=>h i.val i.property,fun h j hj=>h ⟨j,hj⟩⟩
    simp [Set.indicator,F,h]
  change (ν.map T).real D=ν.real D
  rw [←integral_indicator_one hD,←integral_indicator_one hD,
    integral_map hT.aemeasurable hG.aestronglyMeasurable]
  simp_rw [he]
  exact (orderedFKAmbientFreeLimitIntegral_shift c K g hK hg μ hμ (fun i : S=>i.val) F hF hFM).symm

end TFIMCKG
