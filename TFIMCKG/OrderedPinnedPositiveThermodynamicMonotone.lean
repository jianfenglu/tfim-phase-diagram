module
public import TFIMCKG.OrderedNativeFromOrdinaryPhaseCovariance
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Eventual monotonicity of exact plus-marked time-cylinder
probabilities under the physical centered increasing volumes. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal Topology

private theorem orderedThermodynamicSplitSite_measurableSingleton (r R dx dy : ℕ) :
    MeasurableSingletonClass (OrderedDisplacedSplitSite r R dx dy) := by
  constructor
  rintro (x|y)
  · simpa only [Set.image_singleton] using (measurableSet_singleton x).inl_image
  · simpa only [Set.image_singleton] using (measurableSet_singleton y).inr_image

theorem orderedPinnedPositiveCylinder_outer_le
    (r R : ℕ) (hr : r≤R) (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (S : Finset ((ℤ×ℤ)×OrderedWorldlineRationalTime))
    (hFit : ∀ i : S,i.val.1∈orderedLatticeCenteredBox r) :
    (orderedAmbientRationalGibbs R (.pin true) g K true).real (orderedPositiveRationalCylinder S) ≤
    (orderedAmbientRationalGibbs r (.pin true) g K true).real (orderedPositiveRationalCylinder S) := by
  rcases eq_or_lt_of_le hr with he|hlt
  · subst R
    rfl
  let _ : ∀ r R dx dy : ℕ,MeasurableSingletonClass (OrderedDisplacedSplitSite r R dx dy) :=
    orderedThermodynamicSplitSite_measurableSingleton
  let a := R-r
  have hsum : r+a=R := Nat.add_sub_of_le hr
  have ha : 0<(a:ℤ) := by
    have h : 0<a := Nat.sub_pos_of_lt hlt
    exact_mod_cast h
  have h0 : - (a:ℤ)<(0:ℤ) ∧ (0:ℤ)<(a:ℤ) := ⟨by omega,ha⟩
  obtain ⟨dx,dy,fit,center⟩ := orderedDisplacedSquareFit_for_center r a (0,0) h0 h0
  rw [hsum] at fit center
  have hSites (i : S) : ∃ x : Site (2*r+1),orderedCenteredPhysicalSite r x=i.val.1 := by
    change i.val.1 ∈ Set.range (orderedCenteredPhysicalSite r)
    rw [orderedCenteredPhysicalSite_range r]
    exact hFit i
  let xs : S→Site (2*r+1) := fun i=>Classical.choose (hSites i)
  have hxs (i : S) : orderedCenteredPhysicalSite r (xs i)=i.val.1 := Classical.choose_spec (hSites i)
  let ys : S→Site (2*R+1) := fun i=>orderedDisplacedDLRVertexEquiv fit (.inl (xs i))
  have hys (i : S) : orderedCenteredPhysicalSite R (ys i)=i.val.1 := by
    have hz : ((0,0):ℤ×ℤ)=0 := rfl
    rw [orderedDisplacedDLR_innerPhysical fit,center,hz,add_zero,hxs]
  rw [orderedAmbientPositiveCylinder_read_unshifted R S ys hys,
    orderedAmbientPositiveCylinder_read_unshifted r S xs hxs]
  exact orderedDisplacedAllTrue_outer_le_inner fit xs (fun i=>i.val.2) g hg K hK

theorem orderedPinnedPositiveCylinder_limit
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (S : Finset ((ℤ×ℤ)×OrderedWorldlineRationalTime)) :
    ∃ p : ℝ,Tendsto
      (fun R=>(orderedAmbientRationalGibbs R (.pin true) g K true).real (orderedPositiveRationalCylinder S))
      atTop (𝓝 p) := by
  obtain ⟨r0,hr0⟩ := eventually_atTop.1 (orderedFiniteObservationSites_eventual S)
  let f := fun R=>(orderedAmbientRationalGibbs R (.pin true) g K true).real (orderedPositiveRationalCylinder S)
  have ha : AntitoneOn f (Set.Ici r0) := by
    intro r hr R _ h
    exact orderedPinnedPositiveCylinder_outer_le r R h g hg K hK S (hr0 r hr)
  have hb : BddBelow (f '' Set.Ici r0) := by
    refine ⟨0,?_⟩
    rintro _ ⟨r,_,rfl⟩
    exact ENNReal.toReal_nonneg
  exact ⟨_,Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici ha hb⟩

end TFIMCKG
