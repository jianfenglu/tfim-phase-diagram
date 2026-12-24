module
public import TFIMCKG.OrderedFKAmbientFreeESLimit
public import TFIMCKG.OrderedFKAmbientRationalRod

/-! The actual free Edwards–Sokal law has a global measurable
independent fair tape representation. This need not distinguish
any single infinite cluster. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical Topology NNReal ENNReal

def orderedFKAmbientFreePaintRead (z : OrderedFKAmbientDyadicCode×(ℕ→Bool)) :
    OrderedGlobalRationalPath :=
  fun p=>z.2 (orderedRationalFKAddress orderedFKAmbientInsideConnection z.1
    (orderedRationalFKPoint_real p))

theorem orderedFKAmbientFreePaintRead_measurable : Measurable orderedFKAmbientFreePaintRead := by
  apply Measurable.of_eval
  intro p
  let A (C : OrderedFKAmbientDyadicCode) :=
    orderedRationalFKAddress orderedFKAmbientInsideConnection C (orderedRationalFKPoint_real p)
  have hA : Measurable A := orderedRationalFKAddress_measurable orderedFKAmbientInsideConnection
    (fun R q j=>orderedFKAmbientInsideConnection_measurable R q _) _
  apply measurable_to_countable'
  intro b
  have h : (fun z=>orderedFKAmbientFreePaintRead z p) ⁻¹' {b} =
      ⋃ j : ℕ, ((A ⁻¹' {j}) ×ˢ ((fun f : ℕ→Bool=>f j) ⁻¹' {b})) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_prod]
    change z.2 (A z.1)=b ↔ _
    exact ⟨fun hz=>⟨A z.1,rfl,hz⟩,fun ⟨j,hj,h⟩=>hj.symm ▸ h⟩
  rw [h]
  exact MeasurableSet.iUnion (fun j=>
    (hA (measurableSet_singleton j)).prod ((measurable_pi_apply j) (measurableSet_singleton b)))

def orderedFKAmbientFreeFairPaintLaw (μ : Measure OrderedFKAmbientDyadicCode) :
    Measure OrderedGlobalRationalPath :=
  (μ.prod orderedFKFairColorTape).map orderedFKAmbientFreePaintRead

instance orderedFKAmbientFreeFairPaintLaw_probability
    (μ : Measure OrderedFKAmbientDyadicCode) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (orderedFKAmbientFreeFairPaintLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff
    orderedFKAmbientFreePaintRead_measurable.aemeasurable).mpr inferInstance

theorem orderedFKAmbientFreeTrace_card_addresses
    (C : OrderedFKAmbientDyadicCode) (hC : OrderedFKAmbientSimpleDecoded C)
    (S : Finset OrderedRationalFKPoint) :
    (orderedFKColorTrace_freeLabels (orderedFKAmbientInfiniteFreeTrace S C)).card =
      (Finset.univ.image (fun i : S=>orderedRationalFKAddress orderedFKAmbientInsideConnection C
        (orderedFKRationalObservation S i))).card := by
  let p := orderedFKRationalObservation S
  let P (i j : S) := C∈orderedContinuumFKReached orderedFKAmbientInsideConnection (p i) (p j)
  let R (i j : S) : Bool := if P i j then true else false
  let A (i : S) := orderedRationalFKAddress orderedFKAmbientInsideConnection C (p i)
  have hE := orderedFKAmbientReached_equivalence C
  have hS := orderedFKAmbientSameSiteRational_of_simpleDecoded C hC
  have hA (i j : S) : A i=A j ↔ P i j :=
    orderedRationalFKAddress_class_iff orderedFKAmbientInsideConnection hE hS (p i) (p j)
  unfold orderedFKColorTrace_freeLabels orderedFKAmbientInfiniteFreeTrace orderedFKIntrinsicColorTrace
  simp only [Bool.not_false,Bool.true_and,Finset.filter_true]
  change (Finset.univ.image R).card=(Finset.univ.image A).card
  apply orderedFK_card_image_eq_of_kernel
  intro i _ j _
  constructor
  · intro he
    have hself : P i i := hE.refl _
    have hR := congrFun he i
    have hji : P j i := by
      by_contra hn
      simp [R,hself,hn] at hR
    exact ((hA j i).mpr hji).symm
  · intro h
    funext k
    have h' : P i k ↔ P j k := by
      rw [←hA,←hA,h]
    simp only [R,h']

theorem orderedFKAmbientFreeFairPaintLaw_allTrue
    (μ : Measure OrderedFKAmbientDyadicCode) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ C ∂μ,OrderedFKAmbientSimpleDecoded C) (S : Finset OrderedRationalFKPoint) :
    (orderedFKAmbientFreeFairPaintLaw μ).real (orderedPositiveRationalCylinder S) =
      ∫ C,orderedFKColorTrace_allTrue orderedFKFairBitLaw (orderedFKAmbientInfiniteFreeTrace S C) ∂μ := by
  let D := orderedPositiveRationalCylinder S
  let f (z : OrderedFKAmbientDyadicCode×(ℕ→Bool)) :=
    D.indicator (1 : OrderedGlobalRationalPath→ℝ) (orderedFKAmbientFreePaintRead z)
  have hD : MeasurableSet D := orderedPositiveRationalCylinder_measurable S
  have hInd : Measurable (D.indicator (1 : OrderedGlobalRationalPath→ℝ)) := measurable_const.indicator hD
  have hf : Measurable f := hInd.comp orderedFKAmbientFreePaintRead_measurable
  have hBound (z : OrderedFKAmbientDyadicCode×(ℕ→Bool)) : ‖f z‖≤(1:ℝ) := by
    unfold f
    by_cases h : orderedFKAmbientFreePaintRead z∈D <;> simp [h]
  have hInt : Integrable f (μ.prod orderedFKFairColorTape) :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hBound)
  rw [←integral_indicator_one hD,orderedFKAmbientFreeFairPaintLaw,
    integral_map orderedFKAmbientFreePaintRead_measurable.aemeasurable hInd.aestronglyMeasurable]
  change (∫ z,f z ∂μ.prod orderedFKFairColorTape)=_
  rw [integral_prod _ hInt]
  apply integral_congr_ae
  filter_upwards [hμ] with C hC
  let A (i : S) := orderedRationalFKAddress orderedFKAmbientInsideConnection C
    (orderedFKRationalObservation S i)
  let J := Finset.univ.image A
  let B := orderedPositiveRationalCylinder J
  have hB : MeasurableSet B := orderedPositiveRationalCylinder_measurable J
  have hEq (t : ℕ→Bool) : orderedFKAmbientFreePaintRead (C,t)∈D ↔ t∈B := by
    change (∀ p∈S,t (orderedRationalFKAddress orderedFKAmbientInsideConnection C
      (orderedRationalFKPoint_real p))=true) ↔ ∀ j∈J,t j=true
    constructor
    · intro h j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      exact h i.val i.property
    · intro h p hp
      exact h _ (Finset.mem_image.mpr ⟨⟨p,hp⟩,Finset.mem_univ _,rfl⟩)
  have hSection (t : ℕ→Bool) : f (C,t)=B.indicator (1 : (ℕ→Bool)→ℝ) t := by
    simp only [f,Set.indicator,hEq,Pi.one_apply]
  simp_rw [hSection]
  rw [integral_indicator_one hB,measureReal_def,orderedFKFairTape_allTrue,ENNReal.toReal_pow,
    orderedFKColorTrace_allTrue,orderedFKAmbientFreeTrace_card_addresses C hC S]
  simp [J,A,orderedFKAmbientInfiniteFreeTrace,orderedFKIntrinsicColorTrace]

theorem orderedFKAmbientFreeESLimit_eq_freeFairPaint
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence
      (fun R=>orderedFKAmbientFreeDyadicLaw R K hK (g:ℝ) hg) μ)
    (hSupp : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (ν : ProbabilityMeasure OrderedGlobalRationalPath)
    (hν : OrderedMultitimeCylinderConvergence
      (fun R=>orderedAmbientRationalGibbs R .free g K false) ν) :
    (ν:Measure OrderedGlobalRationalPath)=orderedFKAmbientFreeFairPaintLaw μ := by
  apply orderedPositiveRationalCylinders_ext
  intro S
  exact (orderedFKAmbientFreeESLimit_allTrue g hg K hK μ hμ hSupp ν hν S).trans
    (orderedFKAmbientFreeFairPaintLaw_allTrue μ hSupp S).symm

end TFIMCKG
