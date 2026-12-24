module
public import TFIMCKG.OrderedFKAmbientFullBoxRegistration

/-! The finite side of full-box probability registration is the
actual normalized Poisson FK partition evaluated at specified
spacetime points, rather than just an unrelated code predicate. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

variable {I : Type}

theorem orderedFKAmbientDyadicReadout_restrict_centered (R : ℕ)
    (w : PoissonIIDMarks ((OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))×ℝ)) :
    orderedFKDyadicRestrict (orderedFKCenteredTag R) (orderedFKAmbientDyadicReadout R w)=
      orderedFKDyadicOpenCode id orderedFKTagIsDeath w := by
  funext z
  exact orderedFKAmbientDyadicReadout_registered R w (orderedFKCenteredTag R z.1,z.2) z.1 rfl

theorem orderedFKAmbientInsideConnection_native_ae
    (R : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (p q : OrderedContinuumFKPoint) (x y : Site (2*R+1))
    (hx : orderedCenteredPhysicalSite R x=p.1) (hy : orderedCenteredPhysicalSite R y=q.1)
    (Q : Finset ℝ) (hQ : ∀ t∈Q,t∈Set.Ico (0:ℝ) 1)
    (hp : p.2.val∈Q) (hq : q.2.val∈Q) :
    ∀ᵐ w ∂orderedPhysicalFKFreeMarkLaw (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst
      (fun _=>K) (fun _=>hK) g hg,
      orderedFKAmbientDyadicReadout R w∈orderedFKAmbientInsideConnection R p q ↔
      circleGraphMarkedConnected orderedRectBondSrc orderedRectBondDst Q x y p.2.val q.2.val hp hq w := by
  have h := orderedFKDyadicCodeEventuallyConnected_physicalFree_ae
    (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst (fun _=>K) (fun _=>hK) g hg
    Q hQ (x,⟨p.2.val,hp⟩) (y,⟨q.2.val,hq⟩)
  filter_upwards [h] with w hw
  rw [orderedFKAmbientInsideConnection_eq_registered R p q x y hx hy,Set.mem_setOf_eq,
    orderedFKAmbientDyadicReadout_restrict_centered R w]
  exact hw

theorem orderedFKAmbientPartitionWord_measure_eq_native
    (R : ℕ) (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (p q : I→OrderedContinuumFKPoint) (S : Finset I) (b : I→Bool)
    (x y : S→Site (2*R+1))
    (hx : ∀ i : S,orderedCenteredPhysicalSite R (x i)=(p i.val).1)
    (hy : ∀ i : S,orderedCenteredPhysicalSite R (y i)=(q i.val).1)
    (Q : Finset ℝ) (hQ : ∀ t∈Q,t∈Set.Ico (0:ℝ) 1)
    (hp : ∀ i : S,(p i.val).2.val∈Q) (hq : ∀ i : S,(q i.val).2.val∈Q) :
    (orderedFKAmbientFreeDyadicLaw R K hK g hg).real
      (orderedFKPartitionWord (fun i=>orderedFKAmbientInsideConnection R (p i) (q i)) S b) =
    (orderedPhysicalFKFreeMarkLaw (@orderedRectBondSrc (2*R) (2*R)) orderedRectBondDst
      (fun _=>K) (fun _=>hK) g hg).real
      {w | ∀ i : S,
        (circleGraphMarkedConnected orderedRectBondSrc orderedRectBondDst Q (x i) (y i)
          (p i.val).2.val (q i.val).2.val (hp i) (hq i) w ↔ b i.val=true)} := by
  let E : I→Set OrderedFKAmbientDyadicCode := fun i=>orderedFKAmbientInsideConnection R (p i) (q i)
  let D := orderedFKPartitionWord E S b
  have hD : MeasurableSet D := by
    rw [show D=orderedFKPartitionWord E S b from rfl,orderedFKPartitionWord_eq_signed]
    exact orderedFKBitSigned_measurable E (fun i=>orderedFKAmbientInsideConnection_measurable R (p i) (q i)) _ _
  unfold orderedFKAmbientFreeDyadicLaw
  rw [measureReal_def,Measure.map_apply (orderedFKAmbientDyadicReadout_measurable R) hD,measureReal_def]
  congr 1
  apply measure_congr
  have h (i : S) := orderedFKAmbientInsideConnection_native_ae R K g hK hg
    (p i.val) (q i.val) (x i) (y i) (hx i) (hy i) Q hQ (hp i) (hq i)
  filter_upwards [ae_all_iff.mpr h] with w hw
  apply propext
  constructor
  · intro hC i
    exact (hw i).symm.trans (hC i.val i.property)
  · intro hC i hi
    exact (hw ⟨i,hi⟩).trans (hC ⟨i,hi⟩)

end TFIMCKG
