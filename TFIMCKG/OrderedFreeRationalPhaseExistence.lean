module
public import TFIMCKG.OrderedFreeMarkedCylinderMesh

/-! Construct the actual ordinary free rational limit separately from
its identification with wired geometries or signed-phase mixtures. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical Topology NNReal ENNReal

theorem orderedAmbientFreePositiveCylinder_read
    (R : ℕ) (S : Finset ((ℤ×ℤ)×OrderedWorldlineRationalTime))
    (x : S→Site (2*R+1)) (hx : ∀ i,orderedCenteredPhysicalSite R (x i)=i.val.1)
    (g : ℝ≥0) (K : ℝ) :
    (orderedAmbientRationalGibbs R .free g K false).real (orderedPositiveRationalCylinder S) =
    ∫ w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x (fun i=>i.val.2)
      ∂orderedAmbientMarkedGibbs R .free g K := by
  let D := orderedPositiveRationalCylinder S
  let rd := orderedAmbientRationalReadout R false
  let U := orderedAmbientMarkedGibbs R .free g K
  have hD : MeasurableSet D := orderedPositiveRationalCylinder_measurable S
  have hrd : Measurable rd := orderedAmbientRationalReadout_measurable R false
  rw [←integral_indicator_one hD]
  change (∫Z,D.indicator 1 Z ∂U.map rd)=_
  have hF : Measurable (D.indicator (1 : OrderedGlobalRationalPath→ℝ)) :=
    (show Measurable (1 : OrderedGlobalRationalPath→ℝ) from measurable_const).indicator hD
  refine (integral_map hrd.aemeasurable hF.aestronglyMeasurable).trans ?_
  apply integral_congr_ae
  exact ae_of_all _ (fun w=>by
    have he (i : S) : rd w i.val = orderedPoissonWorldlinePath w (x i) ((i.val.2).1:ℝ) := by
      change orderedAmbientRationalReadout R false w (i.val.1,i.val.2)=_
      unfold orderedAmbientRationalReadout
      rw [←hx i,orderedAmbientRationalPad_read]
      rfl
    have hTrue : rd w∈D ↔ ∀ i,orderedPoissonWorldlinePath w (x i) ((i.val.2).1:ℝ)=true := by
      constructor
      · intro h i
        rw [←he i]
        exact h i.val i.property
      · intro h z hz
        exact (he ⟨z,hz⟩).trans (h ⟨z,hz⟩)
    unfold orderedPhysicalAllTrue
    simp [Set.indicator,hTrue])

theorem orderedFreePositiveCylinder_inner_le
    (r R : ℕ) (hr : r≤R) (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (S : Finset ((ℤ×ℤ)×OrderedWorldlineRationalTime))
    (hFit : ∀ i : S,i.val.1∈orderedLatticeCenteredBox r) :
    (orderedAmbientRationalGibbs r .free g K false).real (orderedPositiveRationalCylinder S) ≤
    (orderedAmbientRationalGibbs R .free g K false).real (orderedPositiveRationalCylinder S) := by
  rcases eq_or_lt_of_le hr with he|hlt
  · subst R
    rfl
  let a := R-r
  have hsum : r+a=R := Nat.add_sub_of_le hr
  have ha : 0<(a:ℤ) := by
    have h : 0<a := Nat.sub_pos_of_lt hlt
    exact_mod_cast h
  have h0 : - (a:ℤ)<(0:ℤ) ∧ (0:ℤ)<(a:ℤ) := ⟨by omega,ha⟩
  obtain ⟨dx,dy,fit,center⟩ := orderedDisplacedSquareFit_for_center r a (0,0) h0 h0
  rw [hsum] at fit center
  let ve := orderedDisplacedDLRVertexEquiv fit
  let ee := orderedDisplacedDLREdgeEquiv fit
  let v : Site (2*r+1) ↪ Site (2*R+1) :=
    ⟨fun x=>ve (.inl x),ve.injective.comp Sum.inl_injective⟩
  let e : OrderedRectBond (2*r) (2*r) ↪ OrderedRectBond (2*R) (2*R) :=
    ⟨fun x=>ee (.inl (.inl x)),ee.injective.comp (Sum.inl_injective.comp Sum.inl_injective)⟩
  have hi (z : OrderedRectBond (2*r) (2*r)) :
      (v (orderedRectBondSrc z)=orderedRectBondSrc (e z) ∧
        v (orderedRectBondDst z)=orderedRectBondDst (e z)) ∨
      (v (orderedRectBondSrc z)=orderedRectBondDst (e z) ∧
        v (orderedRectBondDst z)=orderedRectBondSrc (e z)) :=
    orderedDisplacedDLR_incidence fit (.inl (.inl z))
  have hSites (i : S) : ∃ x : Site (2*r+1),orderedCenteredPhysicalSite r x=i.val.1 := by
    change i.val.1 ∈ Set.range (orderedCenteredPhysicalSite r)
    rw [orderedCenteredPhysicalSite_range r]
    exact hFit i
  let xs : S→Site (2*r+1) := fun i=>Classical.choose (hSites i)
  have hxs (i : S) : orderedCenteredPhysicalSite r (xs i)=i.val.1 := Classical.choose_spec (hSites i)
  let ys : S→Site (2*R+1) := fun i=>v (xs i)
  have hys (i : S) : orderedCenteredPhysicalSite R (ys i)=i.val.1 := by
    have hz : ((0,0):ℤ×ℤ)=0 := rfl
    rw [show ys i=ve (.inl (xs i)) from rfl,orderedDisplacedDLR_innerPhysical fit,center,hz,add_zero,hxs]
  rw [orderedAmbientFreePositiveCylinder_read r S xs hxs,orderedAmbientFreePositiveCylinder_read R S ys hys]
  exact orderedFreePhysicalMarked_allTrue_embedding v e orderedRectBondSrc orderedRectBondDst
    orderedRectBondSrc orderedRectBondDst hi g hg K hK xs (fun i=>i.val.2)

theorem orderedFreePositiveCylinder_limit
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (S : Finset ((ℤ×ℤ)×OrderedWorldlineRationalTime)) :
    ∃ p : ℝ,Tendsto
      (fun R=>(orderedAmbientRationalGibbs R .free g K false).real (orderedPositiveRationalCylinder S))
      atTop (𝓝 p) := by
  obtain ⟨r0,hr0⟩ := eventually_atTop.1 (orderedFiniteObservationSites_eventual S)
  let f := fun R=>(orderedAmbientRationalGibbs R .free g K false).real (orderedPositiveRationalCylinder S)
  have ha : MonotoneOn f (Set.Ici r0) := by
    intro r hr R _ h
    exact orderedFreePositiveCylinder_inner_le r R h g hg K hK S (hr0 r hr)
  have hb : BddAbove (f '' Set.Ici r0) := by
    refine ⟨1,?_⟩
    rintro _ ⟨r,_,rfl⟩
    let _ : IsProbabilityMeasure (orderedAmbientRationalGibbs r .free g K false) :=
      orderedAmbientRationalGibbs_isProbability r .free g K false
    change (orderedAmbientRationalGibbs r .free g K false).real (orderedPositiveRationalCylinder S) ≤ 1
    rw [measureReal_def,←ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by simp)).2 prob_le_one
  exact ⟨_,Real.tendsto_atTop_csSup_of_monotoneOn_bddAbove_nat_Ici ha hb⟩

theorem orderedAmbientFree_rationalPhase_exists
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K) :
    ∃ μ : ProbabilityMeasure OrderedGlobalRationalPath,
      OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R .free g K false) μ := by
  let μs (R : ℕ) : ProbabilityMeasure OrderedGlobalRationalPath :=
    ⟨orderedAmbientRationalGibbs R .free g K false,orderedAmbientRationalGibbs_isProbability R .free g K false⟩
  obtain ⟨μ,hμ⟩ := orderedProbabilityMeasure_tendsto_of_positive_limits μs
    (orderedFreePositiveCylinder_limit g hg K hK)
  exact ⟨μ,orderedMultitimeCylinder_of_weak μs μ hμ⟩

theorem orderedAmbientFree_canonicalPhysicalPhase_exists
    [∀ R,∀ x : Site (2*R+1),MeasurableSingletonClass (OrderedSingletonSite x⊕OrderedSingletonOutside x)]
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K) :
    ∃ μ : ProbabilityMeasure OrderedGlobalRationalPath,
      (∀ x (t : OrderedUnitWorldlineTime),
        Measurable (fun w=>orderedCanonicalUnitLeftPath w x t.val)) ∧
      (∀ᵐ w ∂(μ : Measure OrderedGlobalRationalPath),∀ x,
        OrderedWorldlineLeftRegular (orderedCanonicalUnitLeftPath w x)) ∧
      orderedPhysicalWorldlineSupport μ orderedCanonicalUnitLeftPath ∧
      OrderedMultitimeCylinderConvergence (fun R=>orderedAmbientRationalGibbs R .free g K false)
        ((μ : Measure OrderedGlobalRationalPath).map
          (fun w=>orderedWorldlineRationalRead (orderedCanonicalUnitLeftPath w))) := by
  obtain ⟨μ,hμ⟩ := orderedAmbientFree_rationalPhase_exists g hg K hK
  exact ⟨μ,orderedCanonicalRationalLaw_inputs .free false g K μ hμ⟩

end TFIMCKG
