module
public import TFIMCKG.OrderedFKWindowJointAmbientLimit

/-! Literal local restriction of the original larger marked sample.
No extrapolated exterior wire is part of this intrinsic window. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical BigOperators NNReal Topology

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

variable {U B : Type} [Fintype U] [Fintype B] [MeasurableSpace U] [MeasurableSpace B]

def orderedFKWindowRawKeep (e : U↪B) (w : PoissonIIDMarks (B×ℝ)) : Finset (Fin w.1) :=
  Finset.univ.filter (fun j=>∃ u,e u=(w.2 j).1)

def orderedFKWindowRawSublist (e : U↪B) (w : PoissonIIDMarks (B×ℝ)) : PoissonIIDMarks (U×ℝ) :=
  let T := orderedFKWindowRawKeep e w
  let f := T.orderEmbOfFin (k:=T.card) rfl
  ⟨T.card,fun i=>
    (Classical.choose ((Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl i)).2),(w.2 (f i)).2)⟩

theorem orderedFKWindowRawSublist_mark_iff (e : U↪B) (w : PoissonIIDMarks (B×ℝ)) (u : U) (t : ℝ) :
    (∃ j : Fin (orderedFKWindowRawSublist e w).1,(orderedFKWindowRawSublist e w).2 j=(u,t)) ↔
      ∃ k : Fin w.1,w.2 k=(e u,t) := by
  let T := orderedFKWindowRawKeep e w
  let f := T.orderEmbOfFin (k:=T.card) rfl
  let p (j : Fin T.card) := ((Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl j)).2 :
    ∃ u,e u=(w.2 (f j)).1)
  change (∃ j : Fin T.card,(Classical.choose (p j),(w.2 (f j)).2)=(u,t)) ↔ _
  constructor
  · rintro ⟨j,hj⟩
    have ht : (w.2 (f j)).2=t := congrArg (fun z : U×ℝ=>z.2) hj
    have hu : Classical.choose (p j)=u := congrArg (fun z : U×ℝ=>z.1) hj
    exact ⟨f j,Prod.ext ((Classical.choose_spec (p j)).symm.trans (congrArg e hu)) ht⟩
  · rintro ⟨k,hk⟩
    have hT : k∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,(congrArg Prod.fst hk).symm⟩
    have hRan : Set.range f=T := T.range_orderEmbOfFin rfl
    obtain ⟨j,hj⟩ := (show k∈Set.range f from hRan.symm ▸ hT)
    refine ⟨j,Prod.ext ?_ ?_⟩
    · apply e.injective
      rw [Classical.choose_spec (p j),hj]
      exact congrArg Prod.fst hk
    · change (w.2 (f j)).2=t
      rw [hj]
      exact congrArg Prod.snd hk

theorem orderedFKWindowRawSublist_unit (e : U↪B) (w : PoissonIIDMarks (B×ℝ))
    (hW : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1)
    (j : Fin (orderedFKWindowRawSublist e w).1) :
    ((orderedFKWindowRawSublist e w).2 j).2∈Set.Ico (0:ℝ) 1 := by
  let u := ((orderedFKWindowRawSublist e w).2 j).1
  let t := ((orderedFKWindowRawSublist e w).2 j).2
  obtain ⟨k,hk⟩ := (orderedFKWindowRawSublist_mark_iff e w u t).1 ⟨j,by rfl⟩
  exact congrArg Prod.snd hk ▸ hW k

variable {V E I : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
  [MeasurableSingletonClass (E⊕V)]

theorem orderedFKWindowRawSublist_code_eq (R : ℕ)
    (f : E⊕V→OrderedFKAmbientTag)
    (e : E⊕V↪(OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)))
    (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (hfit : ∀ a,orderedFKCenteredTag R (e a)=f a)
    (w : PoissonIIDMarks ((OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))×ℝ)) :
    orderedFKDyadicRestrict f (orderedFKAmbientDyadicReadout R w)=
      orderedFKDyadicOpenCode id orderedFKTagIsDeath (orderedFKWindowRawSublist e w) := by
  funext z
  rcases z with ⟨a,n,i⟩
  have hO : orderedFKMarkOccupies id w (e a,n,i) ↔
      orderedFKMarkOccupies id (orderedFKWindowRawSublist e w) (a,n,i) := by
    unfold orderedFKMarkOccupies
    constructor
    · rintro ⟨j,hj,ht⟩
      obtain ⟨k,hk⟩ := (orderedFKWindowRawSublist_mark_iff e w a (w.2 j).2).2
        ⟨j,Prod.ext hj rfl⟩
      exact ⟨k,congrArg Prod.fst hk,congrArg Prod.snd hk ▸ ht⟩
    · rintro ⟨j,hj,ht⟩
      obtain ⟨k,hk⟩ := (orderedFKWindowRawSublist_mark_iff e w a
        ((orderedFKWindowRawSublist e w).2 j).2).1 ⟨j,Prod.ext hj rfl⟩
      exact ⟨k,congrArg Prod.fst hk,congrArg Prod.snd hk ▸ ht⟩
  have hs : orderedFKTagIsDeath (e a)=orderedFKTagIsDeath a := by
    rw [←hf a,←hfit a]
    cases e a <;> rfl
  change orderedFKAmbientDyadicReadout R w (f a,n,i)=_
  rw [orderedFKAmbientDyadicReadout_registered R w (f a,n,i) (e a) (hfit a)]
  by_cases h : orderedFKMarkOccupies id w (e a,n,i)
  · simp [orderedFKDyadicOpenCode,hs,h,hO.mp h]
  · have hn := mt hO.mpr h
    simp [orderedFKDyadicOpenCode,hs,h,hn]

theorem orderedFKWindowCodeEvent_registered_finite_ae (R : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (s d : E→V) (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q) (f : E⊕V→OrderedFKAmbientTag)
    (e : E⊕V↪(OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)))
    (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (hfit : ∀ a,orderedFKCenteredTag R (e a)=f a) :
    ∀ᵐ w ∂orderedPhysicalFKFreeMarkLaw (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst
      (fun _=>K) (fun _=>hK) g hg,
      orderedFKAmbientDyadicReadout R w∈orderedFKWindowCodeEvent s d Q S A f ↔
        orderedFKWindowJoint_circle s d Q S A (orderedFKWindowRawSublist e w) := by
  let J : OrderedRectBond (2*R) (2*R)→ℝ := fun _=>K
  let src := @orderedRectBondSrc (2*R) (2*R)
  let dst := @orderedRectBondDst (2*R) (2*R)
  let r := graphPoissonTotalIntensity (V:=Site (2*R+1)) J (fun _=>hK) g hg.le
  let p := orderedGraphPhysicalTagMass (V:=Site (2*R+1)) J (fun _=>hK) g hg
  have hA := (orderedPhysicalFKFreeMarkLaw_absolutelyContinuous src dst J (fun _=>hK) g hg).ae_le
  have hW := (markedPoissonCircle_ae_timeSupport r p (orderedGraphPhysicalTagMass_sum J (fun _=>hK) g hg) ∅)
  apply (hW.filter_mono hA).mono
  intro w hw
  unfold orderedFKWindowCodeEvent
  rw [Set.mem_setOf_eq,orderedFKWindowRawSublist_code_eq R f e hf hfit w]
  exact orderedFKWindowJoint_eventual_supported_sample s d _ Q
    (orderedFKWindowRawSublist_unit e w (fun j=>(hw j).1)) hQ S A

end TFIMCKG
