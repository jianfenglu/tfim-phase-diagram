module
public import TFIMCKG.OrderedFKFiniteWiredTraceLaw
public import TFIMCKG.OrderedPhysicalShiftSqueeze
public import TFIMCKG.OrderedBGWiredDyadicPhysicalRegistration

/-! Exact finite plus-wall trace for the actual native marked Gibbs
law, on the fixed rational observations that really fit. The unused
small boxes may default to the center; the fit holds eventually. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter Set
open scoped Classical Topology NNReal

theorem orderedPhysicalWiredTraceLaw_probability {V E I : Type}
    [Fintype V] [Fintype E] [Nonempty V]
    [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)]
    (s d : E→V) (P : Set V) (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (g : ℝ) (hg : 0<g) (Q : Finset ℝ) (obs : I→CircleGraphQuery V Q) :
    IsProbabilityMeasure (orderedPhysicalWiredTraceLaw s d P J hJ g hg Q obs) := by
  let C := orderedWiredMeasurableCircleTrace s d P Q
  let U (w : PoissonIIDMarks ((E⊕V)×ℝ)) : OrderedFKColorTrace I :=
    (fun i j=>(C w).1 (obs i) (obs j),fun i=>(C w).2 (obs i))
  have hC := orderedWiredMeasurableCircleTrace_measurable s d P Q
  have hU : Measurable U :=
    (Measurable.of_eval (fun i=>Measurable.of_eval (fun j=>
      (measurable_pi_apply (obs j)).comp ((measurable_pi_apply (obs i)).comp (measurable_fst.comp hC))))).prodMk
      (Measurable.of_eval (fun i=>(measurable_pi_apply (obs i)).comp (measurable_snd.comp hC)))
  letI := orderedPhysicalFKWiredMarkLaw_isProbability s d P J hJ g hg
  exact (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance

attribute [local instance] orderedHaloAugmentedTag_measurableSpace orderedHaloAugmentedTag_measurableSingleton

def orderedFKAmbientObservationSite (R : ℕ) (p : OrderedRationalFKPoint) : Site (2*R+1) :=
  if h : ∃ x, orderedCenteredPhysicalSite R x=p.1 then Classical.choose h else criticalBoxCenter R

theorem orderedFKAmbientObservationSite_registered (R : ℕ) (p : OrderedRationalFKPoint)
    (h : p.1∈orderedLatticeCenteredBox R) :
    orderedCenteredPhysicalSite R (orderedFKAmbientObservationSite R p)=p.1 := by
  have hex : ∃ x,orderedCenteredPhysicalSite R x=p.1 := by
    change p.1∈Set.range (orderedCenteredPhysicalSite R)
    rw [orderedCenteredPhysicalSite_range R]
    exact h
  unfold orderedFKAmbientObservationSite
  rw [dif_pos hex]
  exact Classical.choose_spec hex

def orderedFKAmbientFinitePlusTraceLaw
    (K : ℝ) (hK : 0≤K) (g : ℝ≥0) (hg : 0<(g:ℝ))
    (S : Finset OrderedRationalFKPoint) (R : ℕ) : Measure (OrderedFKColorTrace S) :=
  orderedPhysicalWiredTraceLaw
    (ghostFieldGraphSrc (@orderedRectBondSrc (2*R) (2*R)) (criticalExitInner R))
    (ghostFieldGraphDst (@orderedRectBondDst (2*R) (2*R)))
    ({Sum.inr ()}:Set (Site (2*R+1)⊕Unit)) (fun _=>K) (fun _=>hK) (g:ℝ) hg
    (orderedPhysicalPlusQueryTimes (fun i : S=>i.val.2))
    (orderedPhysicalPlusQuery (fun i : S=>orderedFKAmbientObservationSite R i.val) (fun i=>i.val.2))

theorem orderedFKAmbientFinitePlusTraceLaw_probability
    (K : ℝ) (hK : 0≤K) (g : ℝ≥0) (hg : 0<(g:ℝ))
    (S : Finset OrderedRationalFKPoint) (R : ℕ) :
    IsProbabilityMeasure (orderedFKAmbientFinitePlusTraceLaw K hK g hg S R) := by
  unfold orderedFKAmbientFinitePlusTraceLaw
  exact orderedPhysicalWiredTraceLaw_probability _ _ _ _ _ _ _ _ _

theorem orderedFKAmbientFinitePlusTraceLaw_registered
    (K : ℝ) (hK : 0≤K) (g : ℝ≥0) (hg : 0<(g:ℝ)) :
    OrderedFKFiniteTraceRegistration (fun R=>orderedAmbientRationalGibbs R (.pin true) g K true)
      (Measure.dirac true) (orderedFKAmbientFinitePlusTraceLaw K hK g hg) := by
  refine ⟨orderedFKAmbientFinitePlusTraceLaw_probability K hK g hg,?_⟩
  intro S
  filter_upwards [orderedFiniteObservationSites_eventual S] with R hR
  let x (i : S) := orderedFKAmbientObservationSite R i.val
  let q (i : S) := i.val.2
  let Q := orderedPhysicalPlusQueryTimes q
  let s := @orderedRectBondSrc (2*R) (2*R)
  let d := @orderedRectBondDst (2*R) (2*R)
  let h : CriticalSquareExit R→Site (2*R+1) := criticalExitInner R
  have hx (i : S) : orderedCenteredPhysicalSite R (x i)=i.val.1 :=
    orderedFKAmbientObservationSite_registered R i.val (hR i)
  have hQ (t : ℝ) (ht : t∈Q) : t∈Set.Ico (0:ℝ) 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact (orderedRationalFKPoint_real i.val).2.property
  let C := orderedFKColorTrace_allTrue (I:=S) (Measure.dirac true)
  have hC : Measurable C := measurable_of_countable _
  rw [orderedAmbientPositiveCylinder_read_unshifted R S x hx g K]
  change (∫ w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x q
      ∂orderedPlusPhysicalMarkedGibbs s d h g K)=_
  exact (orderedPlusPhysical_allTrue_eq_wiredMarkLaw_integral s d h g hg K hK x q).trans
    (orderedPhysicalWiredTraceLaw_integral (ghostFieldGraphSrc s h) (ghostFieldGraphDst d)
      ({Sum.inr ()}:Set (Site (2*R+1)⊕Unit)) (fun _=>K) (fun _=>hK) (g:ℝ) hg Q hQ
      (orderedPhysicalPlusQuery x q) C hC).symm

end TFIMCKG
