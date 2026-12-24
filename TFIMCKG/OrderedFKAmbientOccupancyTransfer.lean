module
public import TFIMCKG.OrderedFKAmbientFreeDyadicLimit
public import TFIMCKG.OrderedFKCoarseOccupancyPairCircle

/-! Local one- and two-tag upper bounds pass to the actual ambient free
Boolean code limit, with no sign inversion for death occupancy. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology ENNReal

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

def orderedFKAmbientDyadicOccupied (z : OrderedFKDyadicIndex OrderedFKAmbientTag)
    (C : OrderedFKAmbientDyadicCode) : Prop :=
  C z = !(orderedFKAmbientIsDeath z.1)

theorem orderedFKAmbientDyadicOccupied_measurable (z : OrderedFKDyadicIndex OrderedFKAmbientTag) :
    MeasurableSet {C : OrderedFKAmbientDyadicCode | orderedFKAmbientDyadicOccupied z C} :=
  (measurable_pi_apply z) (measurableSet_singleton _)

def orderedFKAmbientDyadicTagRate (K g : ℝ) (z : OrderedFKAmbientTag) : ℝ :=
  if orderedFKAmbientIsDeath z then 4*g else 2*K

def orderedFKAmbientDyadicLocalBound (K g : ℝ) (z : OrderedFKDyadicIndex OrderedFKAmbientTag) : ℝ :=
  orderedFKAmbientDyadicTagRate K g z.1*((2:ℝ)^z.2.1)⁻¹

theorem orderedFKAmbientDyadicOccupancy_read (R : ℕ)
    (w : PoissonIIDMarks ((OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))×ℝ))
    (z : OrderedFKDyadicIndex OrderedFKAmbientTag) (q : OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))
    (hq : orderedFKCenteredTag R q=z.1) :
    orderedFKAmbientDyadicOccupied z (orderedFKAmbientDyadicReadout R w) ↔
      orderedFKMarkOccupies id w (q,z.2) := by
  have he : orderedFKAmbientIsDeath z.1=orderedFKTagIsDeath q := by
    rw [←hq]; cases q <;> rfl
  unfold orderedFKAmbientDyadicOccupied
  rw [orderedFKAmbientDyadicReadout_registered R w z q hq,he]
  by_cases H : orderedFKMarkOccupies id w (q,z.2) <;> cases hb : orderedFKTagIsDeath q <;>
    simp [orderedFKDyadicOpenCode,H,hb]

theorem orderedFKAmbientDyadicTagRate_read (R : ℕ) (K g : ℝ) (z : OrderedFKAmbientTag)
    (q : OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)) (hq : orderedFKCenteredTag R q=z) :
    orderedFKAmbientDyadicTagRate K g z=orderedFKMarkTagRate (fun _=>K) g q := by
  rw [←hq]
  cases q <;> rfl

theorem orderedFKAmbientFreeDyadic_occupancy_probability_le (R : ℕ)
    (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) (z : OrderedFKDyadicIndex OrderedFKAmbientTag)
    (q : OrderedRectBond (2*R) (2*R)⊕Site (2*R+1)) (hq : orderedFKCenteredTag R q=z.1) :
    (orderedFKAmbientFreeDyadicLaw R K hK g hg).real {C|orderedFKAmbientDyadicOccupied z C}≤
      orderedFKAmbientDyadicLocalBound K g z := by
  rw [orderedFKAmbientFreeDyadicLaw,measureReal_def,
    Measure.map_apply (orderedFKAmbientDyadicReadout_measurable R) (orderedFKAmbientDyadicOccupied_measurable z)]
  have hreg : orderedFKAmbientDyadicReadout R ⁻¹' {C|orderedFKAmbientDyadicOccupied z C}=
      {w|orderedFKMarkOccupies id w (q,z.2)} := by
    ext w
    exact orderedFKAmbientDyadicOccupancy_read R w z q hq
  rw [hreg]
  unfold orderedFKAmbientDyadicLocalBound
  rw [orderedFKAmbientDyadicTagRate_read R K g z.1 q hq]
  exact orderedPhysicalFKDyadic_occupancy_probability_le orderedRectBondSrc orderedRectBondDst
    (fun _=>K) (fun _=>hK) g hg (q,z.2)

theorem orderedFKAmbientFreeDyadic_occupancy_pair_probability_le (R : ℕ)
    (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) (z z' : OrderedFKDyadicIndex OrderedFKAmbientTag)
    (hd : z.1≠z'.1 ∨ orderedFKDyadicCutsApart z z') (q q' : OrderedRectBond (2*R) (2*R)⊕Site (2*R+1))
    (hq : orderedFKCenteredTag R q=z.1) (hq' : orderedFKCenteredTag R q'=z'.1) :
    (orderedFKAmbientFreeDyadicLaw R K hK g hg).real
      {C|orderedFKAmbientDyadicOccupied z C∧orderedFKAmbientDyadicOccupied z' C}≤
      orderedFKAmbientDyadicLocalBound K g z * orderedFKAmbientDyadicLocalBound K g z' := by
  have hA : MeasurableSet {C|orderedFKAmbientDyadicOccupied z C∧orderedFKAmbientDyadicOccupied z' C} :=
    (orderedFKAmbientDyadicOccupied_measurable z).inter (orderedFKAmbientDyadicOccupied_measurable z')
  rw [orderedFKAmbientFreeDyadicLaw,measureReal_def,
    Measure.map_apply (orderedFKAmbientDyadicReadout_measurable R) hA]
  have hreg : orderedFKAmbientDyadicReadout R ⁻¹' {C|orderedFKAmbientDyadicOccupied z C∧
      orderedFKAmbientDyadicOccupied z' C} =
      {w|orderedFKMarkOccupies id w (q,z.2)∧orderedFKMarkOccupies id w (q',z'.2)} := by
    ext w
    exact (orderedFKAmbientDyadicOccupancy_read R w z q hq).and
      (orderedFKAmbientDyadicOccupancy_read R w z' q' hq')
  rw [hreg]
  unfold orderedFKAmbientDyadicLocalBound
  rw [orderedFKAmbientDyadicTagRate_read R K g z.1 q hq,orderedFKAmbientDyadicTagRate_read R K g z'.1 q' hq']
  exact orderedPhysicalFKDyadic_occupancy_pair_probability_le orderedRectBondSrc orderedRectBondDst
    (fun _=>K) (fun _=>hK) g hg (q,z.2) (q',z'.2)
    (hd.imp (fun hn he=>hn (hq.symm.trans ((congrArg (orderedFKCenteredTag R) he).trans hq'))) id)

end TFIMCKG
