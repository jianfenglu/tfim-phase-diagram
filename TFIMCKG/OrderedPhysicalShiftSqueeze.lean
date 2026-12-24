module
public import TFIMCKG.OrderedDisplacedFinitePlusComparison
public import TFIMCKG.OrderedNativePhaseCovariance

/-! Actual cofinal shifted centered boxes compare the same finite
rational observations in both inclusions, with one full wall collar. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal ENNReal Topology

theorem orderedDisplacedSquareFit_for_center (r a : ℕ) (c : ℤ×ℤ)
    (h₁ : -(a:ℤ)<c.1 ∧ c.1<(a:ℤ)) (h₂ : -(a:ℤ)<c.2 ∧ c.2<(a:ℤ)) :
    ∃ dx dy, OrderedDisplacedSquareFit r (r+a) dx dy ∧
      orderedDisplacedSquareCenter r (r+a) dx dy=c := by
  let dx := ((a:ℤ)+c.1).toNat
  let dy := ((a:ℤ)+c.2).toNat
  have hx : (dx:ℤ)=(a:ℤ)+c.1 := Int.toNat_of_nonneg (by omega)
  have hy : (dy:ℤ)=(a:ℤ)+c.2 := Int.toNat_of_nonneg (by omega)
  refine ⟨dx,dy,⟨by omega,by omega,by omega,by omega⟩,?_⟩
  apply Prod.ext
  · change ((dx+r:ℕ):ℤ)-((r+a:ℕ):ℤ)=c.1
    omega
  · change ((dy+r:ℕ):ℤ)-((r+a:ℕ):ℤ)=c.2
    omega

theorem orderedCoord_gt_negNatAbs (c : ℤ) (a : ℕ) (h : c.natAbs<a) :
    -(a:ℤ)<c ∧ c<(a:ℤ) := by
  have h' : |c|<(a:ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  exact abs_lt.mp h'

theorem orderedFiniteObservationSites_eventual
    (S : Finset ((ℤ×ℤ)×OrderedWorldlineRationalTime)) :
    ∀ᶠ R in atTop,∀ i : S,(i.val).1∈orderedLatticeCenteredBox R := by
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_ge_atTop (max i.val.1.1.natAbs i.val.1.2.natAbs)] with R h
  have hx : |i.val.1.1|≤(R:ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (le_max_left _ _).trans h
  have hy : |i.val.1.2|≤(R:ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (le_max_right _ _).trans h
  exact ⟨(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2⟩

theorem orderedAmbientPositiveCylinder_read
    (R : ℕ) (shift : ℤ×ℤ)
    (S : Finset ((ℤ×ℤ)×OrderedWorldlineRationalTime))
    (x : S→Site (2*R+1))
    (hx : ∀ i,orderedCenteredPhysicalSite R (x i)=i.val.1+shift)
    (g : ℝ≥0) (K : ℝ) :
    ((orderedAmbientRationalGibbs R (.pin true) g K true).map (orderedRationalGlobalShift shift)).real
      (orderedPositiveRationalCylinder S) =
    ∫ w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x (fun i=>i.val.2)
      ∂orderedAmbientMarkedGibbs R (.pin true) g K := by
  let D := orderedPositiveRationalCylinder S
  let T := orderedRationalGlobalShift shift
  let rd := orderedAmbientRationalReadout R true
  let U := orderedAmbientMarkedGibbs R (.pin true) g K
  have hD : MeasurableSet D := orderedPositiveRationalCylinder_measurable S
  have hT : Measurable T := orderedRationalGlobalShift_measurable shift
  have hrd : Measurable rd := orderedAmbientRationalReadout_measurable R true
  rw [←integral_indicator_one hD]
  change (∫Z,D.indicator 1 Z ∂(U.map rd).map T)=_
  rw [Measure.map_map hT hrd]
  have hF : Measurable (D.indicator (1 : OrderedGlobalRationalPath→ℝ)) :=
    (show Measurable (1 : OrderedGlobalRationalPath→ℝ) from measurable_const).indicator hD
  refine (integral_map (hT.comp hrd).aemeasurable hF.aestronglyMeasurable).trans ?_
  apply integral_congr_ae
  exact ae_of_all _ (fun w=>by
    have he (i : S) : (T (rd w)) i.val =
        orderedPoissonWorldlinePath w (x i) ((i.val.2).1:ℝ) := by
      change orderedAmbientRationalReadout R true w (i.val.1+shift,i.val.2)=_
      unfold orderedAmbientRationalReadout
      rw [←hx i,orderedAmbientRationalPad_read]
      rfl
    have hTrue : T (rd w)∈D ↔ ∀ i,orderedPoissonWorldlinePath w (x i) ((i.val.2).1:ℝ)=true := by
      constructor
      · intro h i
        rw [←he i]
        exact h i.val i.property
      · intro h z hz
        exact (he ⟨z,hz⟩).trans (h ⟨z,hz⟩)
    unfold orderedPhysicalAllTrue
    simp [Set.indicator,hTrue])

theorem orderedAmbientPositiveCylinder_read_unshifted
    (R : ℕ) (S : Finset ((ℤ×ℤ)×OrderedWorldlineRationalTime))
    (x : S→Site (2*R+1)) (hx : ∀ i,orderedCenteredPhysicalSite R (x i)=i.val.1)
    (g : ℝ≥0) (K : ℝ) :
    (orderedAmbientRationalGibbs R (.pin true) g K true).real (orderedPositiveRationalCylinder S) =
    ∫ w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x (fun i=>i.val.2)
      ∂orderedAmbientMarkedGibbs R (.pin true) g K := by
  have hz : ((0,0):ℤ×ℤ)=0 := rfl
  have h := orderedAmbientPositiveCylinder_read R (0,0) S x
    (fun i=>by simpa [hz] using hx i) g K
  have hzero : orderedRationalGlobalShift (0,0)=id := by
    funext Z z
    simp [orderedRationalGlobalShift,hz]
  rw [hzero,Measure.map_id] at h
  exact h

private theorem orderedDisplacedSplitSite_measurableSingleton (r R dx dy : ℕ) :
    MeasurableSingletonClass (OrderedDisplacedSplitSite r R dx dy) := by
  constructor
  rintro (x|y)
  · simpa only [Set.image_singleton] using (measurableSet_singleton x).inl_image
  · simpa only [Set.image_singleton] using (measurableSet_singleton y).inr_image

theorem orderedPinnedFiniteShiftSqueeze_actual
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K) : OrderedPinnedFiniteShiftSqueeze g K := by
  let _ : ∀ r R dx dy : ℕ,MeasurableSingletonClass (OrderedDisplacedSplitSite r R dx dy) :=
    orderedDisplacedSplitSite_measurableSingleton
  intro c S
  dsimp only
  let a := max c.1.natAbs c.2.natAbs+1
  have h₁ : -(a:ℤ)<c.1 ∧ c.1<(a:ℤ) :=
    orderedCoord_gt_negNatAbs c.1 a (Nat.lt_succ_of_le (le_max_left _ _))
  have h₂ : -(a:ℤ)<c.2 ∧ c.2<(a:ℤ) :=
    orderedCoord_gt_negNatAbs c.2 a (Nat.lt_succ_of_le (le_max_right _ _))
  filter_upwards [orderedFiniteObservationSites_eventual S] with R hSmall
  have hSites : ∀ i : S,∃ x : Site (2*R+1),orderedCenteredPhysicalSite R x=i.val.1 := by
    intro i
    have h := hSmall i
    rw [←orderedCenteredPhysicalSite_range R] at h
    exact h
  let x₀ : S→Site (2*R+1) := fun i=>Classical.choose (hSites i)
  have hx₀ (i : S) : orderedCenteredPhysicalSite R (x₀ i)=i.val.1 := Classical.choose_spec (hSites i)
  obtain ⟨dx,dy,fit,center⟩ := orderedDisplacedSquareFit_for_center R a c h₁ h₂
  let x₁ : S→Site (2*(R+a)+1) := fun i=>orderedDisplacedDLRVertexEquiv fit (.inl (x₀ i))
  have hx₁ (i : S) : orderedCenteredPhysicalSite (R+a) (x₁ i)=i.val.1+c := by
    rw [orderedDisplacedDLR_innerPhysical fit,center,hx₀]
  have h₁' : -(a:ℤ)<(-c).1 ∧ (-c).1<(a:ℤ) := by change -(a:ℤ)< -c.1 ∧ -c.1<(a:ℤ); omega
  have h₂' : -(a:ℤ)<(-c).2 ∧ (-c).2<(a:ℤ) := by change -(a:ℤ)< -c.2 ∧ -c.2<(a:ℤ); omega
  obtain ⟨dx',dy',fit',center'⟩ := orderedDisplacedSquareFit_for_center (R+a) a (-c) h₁' h₂'
  let x₂ : S→Site (2*(R+a+a)+1) := fun i=>orderedDisplacedDLRVertexEquiv fit' (.inl (x₁ i))
  have hx₂ (i : S) : orderedCenteredPhysicalSite (R+a+a) (x₂ i)=i.val.1 := by
    rw [orderedDisplacedDLR_innerPhysical fit',center',hx₁]
    abel
  change _≤((orderedAmbientRationalGibbs (R+a) (.pin true) g K true).map (orderedRationalGlobalShift c)).real
    (orderedPositiveRationalCylinder S) ∧ _ ≤ _
  rw [orderedAmbientPositiveCylinder_read_unshifted (R+a+a) S x₂ hx₂,
    orderedAmbientPositiveCylinder_read (R+a) c S x₁ hx₁,
    orderedAmbientPositiveCylinder_read_unshifted R S x₀ hx₀]
  exact ⟨orderedDisplacedAllTrue_outer_le_inner fit' x₁ (fun i=>i.val.2) g hg K hK,
    orderedDisplacedAllTrue_outer_le_inner fit x₀ (fun i=>i.val.2) g hg K hK⟩

end TFIMCKG
