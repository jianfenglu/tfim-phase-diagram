module
public import TFIMCKG.OrderedFKAmbientTagGeometry
public import TFIMCKG.OrderedFKDyadicFreeCylinderLimit
public import TFIMCKG.OrderedFKDyadicProjective

/-! The actual finite centered free FK law pushed to a common physical
dyadic carrier. Positive cylinders have monotone thermodynamic limits,
which fixes a consistent refined Boolean code. No decoding to individual
infinite-volume marks or fixed-window connectivity limit is asserted. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology NNReal ENNReal

abbrev orderedFKCenteredTag_measurableSpace (R : ℕ) :
    MeasurableSpace (OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)) := ⊤

def orderedFKCenteredTag_measurableSingleton (R : ℕ) :
    @MeasurableSingletonClass (OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))
      (orderedFKCenteredTag_measurableSpace R) := by
  refine @MeasurableSingletonClass.mk _ (orderedFKCenteredTag_measurableSpace R) ?_
  intro
  trivial

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

abbrev OrderedFKAmbientDyadicCode := OrderedFKDyadicIndex OrderedFKAmbientTag→Bool

def orderedFKAmbientDyadicReadout (R : ℕ)
    (w : PoissonIIDMarks ((OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))×ℝ)) :
    OrderedFKAmbientDyadicCode :=
  orderedFKDyadicOpenCode (orderedFKCenteredTag R) orderedFKAmbientIsDeath w

theorem orderedFKAmbientDyadicReadout_measurable (R : ℕ) :
    Measurable (orderedFKAmbientDyadicReadout R) :=
  orderedFKDyadicOpenCode_measurable _ (measurable_of_countable _) _

def orderedFKAmbientFreeDyadicLaw (R : ℕ) (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) :
    Measure OrderedFKAmbientDyadicCode :=
  (orderedPhysicalFKFreeMarkLaw (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst
    (fun _=>K) (fun _=>hK) g hg).map (orderedFKAmbientDyadicReadout R)

theorem orderedFKAmbientFreeDyadicLaw_isProbability (R : ℕ) (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) :
    IsProbabilityMeasure (orderedFKAmbientFreeDyadicLaw R K hK g hg) := by
  let ν := orderedPhysicalFKFreeMarkLaw (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst
    (fun _=>K) (fun _=>hK) g hg
  haveI : IsProbabilityMeasure ν := orderedPhysicalFKFreeMarkLaw_isProbability _ _ _ _ _ _
  exact (Measure.isProbabilityMeasure_map_iff (orderedFKAmbientDyadicReadout_measurable R).aemeasurable).mpr inferInstance

theorem orderedFKAmbientDyadicReadout_registered (R : ℕ)
    (w : PoissonIIDMarks ((OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))×ℝ))
    (z : OrderedFKDyadicIndex OrderedFKAmbientTag) (q : OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))
    (hq : orderedFKCenteredTag R q=z.1) :
    orderedFKAmbientDyadicReadout R w z=orderedFKDyadicOpenCode id orderedFKTagIsDeath w (q,z.2) := by
  have hD : orderedFKAmbientIsDeath z.1=orderedFKTagIsDeath q := by
    rw [←hq]
    cases q <;> rfl
  have hO : orderedFKMarkOccupies (orderedFKCenteredTag R) w z ↔
      orderedFKMarkOccupies id w (q,z.2) := by
    unfold orderedFKMarkOccupies
    constructor
    · rintro ⟨j,hj,ht⟩
      exact ⟨j,orderedFKCenteredTag_injective R (hj.trans hq.symm),ht⟩
    · rintro ⟨j,hj,ht⟩
      exact ⟨j,(congrArg (orderedFKCenteredTag R) hj).trans hq,ht⟩
  by_cases h : orderedFKMarkOccupies id w (q,z.2)
  · simp [orderedFKAmbientDyadicReadout,orderedFKDyadicOpenCode,hD,h,hO.mpr h]
  · have hn := mt hO.mp h
    simp [orderedFKAmbientDyadicReadout,orderedFKDyadicOpenCode,hD,h,hn]

theorem orderedFKAmbientFreeDyadicLaw_read (R : ℕ) (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g)
    (S : Finset (OrderedFKDyadicIndex OrderedFKAmbientTag))
    (q : S→OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))
    (hq : ∀ i,orderedFKCenteredTag R (q i)=i.val.1) :
    (orderedFKAmbientFreeDyadicLaw R K hK g hg).real (orderedPositiveRationalCylinder S)=
      ∫w,orderedFKDyadicPositiveCircle (fun i=>(q i,i.val.2)) w
        ∂orderedPhysicalFKFreeMarkLaw (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst
          (fun _=>K) (fun _=>hK) g hg := by
  let D := orderedPositiveRationalCylinder S
  let ν := orderedPhysicalFKFreeMarkLaw (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst
    (fun _=>K) (fun _=>hK) g hg
  change (ν.map (orderedFKAmbientDyadicReadout R)).real D=_
  have hD := orderedPositiveRationalCylinder_measurable S
  rw [←integral_indicator_one hD]
  have hI : Measurable (D.indicator (1 : OrderedFKAmbientDyadicCode→ℝ)) :=
    (show Measurable (1 : OrderedFKAmbientDyadicCode→ℝ) from measurable_const).indicator hD
  rw [integral_map (orderedFKAmbientDyadicReadout_measurable R).aemeasurable hI.aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  have he (i : S) := orderedFKAmbientDyadicReadout_registered R w i.val (q i) (hq i)
  have h : (orderedFKAmbientDyadicReadout R w∈D) ↔
      (∀ i : S,orderedFKDyadicOpenCode id orderedFKTagIsDeath w (q i,i.val.2)=true) := by
    constructor
    · intro hh i
      rw [←he i]
      exact hh _ i.property
    · intro hh z hz
      exact (he ⟨z,hz⟩).trans (hh ⟨z,hz⟩)
  simp [Set.indicator,orderedFKDyadicPositiveCircle,h]

theorem orderedFKAmbientFreeDyadicLaw_consistent (R : ℕ) (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) :
    ∀ᵐ C ∂orderedFKAmbientFreeDyadicLaw R K hK g hg,
        OrderedFKDyadicConsistent orderedFKAmbientIsDeath C := by
  unfold orderedFKAmbientFreeDyadicLaw
  have hm : MeasurableSet {C : OrderedFKAmbientDyadicCode | OrderedFKDyadicConsistent orderedFKAmbientIsDeath C} := by
    let P (a : OrderedFKAmbientTag) (n i : ℕ) (C : OrderedFKAmbientDyadicCode) : Prop :=
      C (a,n,i)=(if orderedFKAmbientIsDeath a then C (a,n+1,2*i) && C (a,n+1,2*i+1)
                  else C (a,n+1,2*i) || C (a,n+1,2*i+1))
    have he : {C : OrderedFKAmbientDyadicCode | OrderedFKDyadicConsistent orderedFKAmbientIsDeath C}=
        ⋂ a,⋂ n,⋂ i,{C | P a n i C} := by ext C; simp [OrderedFKDyadicConsistent,P]
    rw [he]
    refine MeasurableSet.iInter (fun a=>MeasurableSet.iInter (fun n=>MeasurableSet.iInter (fun i=>?_)))
    let A : Set OrderedFKAmbientDyadicCode := {C | ¬P a n i C}
    let F := A.indicator (1 : OrderedFKAmbientDyadicCode→ℝ)
    have hF : Measurable F := orderedFiniteRationalObservable_measurable
      (orderedFKDyadic_bad_finite orderedFKAmbientIsDeath a n i)
    have hEq : {C | P a n i C}=F ⁻¹' ({0} : Set ℝ) := by
      ext C
      by_cases h : P a n i C <;> simp [F,A,Set.indicator,h]
    rw [hEq]
    exact hF (measurableSet_singleton 0)
  apply (ae_map_iff (orderedFKAmbientDyadicReadout_measurable R).aemeasurable hm).2
  apply ae_of_all
  intro w
  exact orderedFKDyadicOpenCode_consistent (orderedFKCenteredTag R) orderedFKAmbientIsDeath w

end TFIMCKG
