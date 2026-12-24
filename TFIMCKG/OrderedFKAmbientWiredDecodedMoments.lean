module
public import TFIMCKG.OrderedBGWiredDyadicPhysicalLimit
public import TFIMCKG.OrderedFKWiredDyadicOccupancyBounds
public import TFIMCKG.OrderedFKAmbientDecodedMoments

/-! The physical wired BG dyadic limit satisfies the same uniform
one/two occupancy bounds as the free one, proved directly on its literal
normalized wired measures rather than by using free/wired equality. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal

set_option warn.classDefReducibility false

attribute [local instance] orderedFKCenteredTag_measurableSpace orderedFKCenteredTag_measurableSingleton

theorem orderedFKAmbientTag_eventually_fits_succ (z : OrderedFKAmbientTag) :
    ∀ᶠ R : ℕ in atTop,∃ q,orderedFKCenteredTag (R+1) q=z := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp (orderedFKAmbientTag_eventually_fits z)
  exact eventually_atTop.mpr ⟨r,fun R hR=>hr (R+1) (hR.trans (Nat.le_succ R))⟩

theorem orderedFKAmbientWiredShellDyadic_occupancy_probability_le (R : ℕ)
    (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) (z : OrderedFKDyadicIndex OrderedFKAmbientTag)
    (q : OrderedRectBond (2*(R+1)) (2*(R+1))⊕Site (2*(R+1)+1)) (hq : orderedFKCenteredTag (R+1) q=z.1) :
    (orderedFKAmbientWiredShellDyadicLaw R K hK g hg).real {C|orderedFKAmbientDyadicOccupied z C}≤
      orderedFKAmbientDyadicLocalBound K g z := by
  rw [orderedFKAmbientWiredShellDyadicLaw,measureReal_def,
    Measure.map_apply (orderedFKAmbientDyadicReadout_measurable (R+1)) (orderedFKAmbientDyadicOccupied_measurable z)]
  have hreg : orderedFKAmbientDyadicReadout (R+1) ⁻¹' {C|orderedFKAmbientDyadicOccupied z C}=
      {w|orderedFKMarkOccupies id w (q,z.2)} := by
    ext w
    exact orderedFKAmbientDyadicOccupancy_read (R+1) w z q hq
  rw [hreg]
  unfold orderedFKAmbientDyadicLocalBound
  rw [orderedFKAmbientDyadicTagRate_read (R+1) K g z.1 q hq]
  exact orderedPhysicalFKWiredDyadic_occupancy_probability_le orderedRectBondSrc orderedRectBondDst
    (orderedCenteredHaloPinned R (R+1)) (orderedCenteredHaloPinned_nonempty (Nat.lt_succ_self R))
    (fun _=>K) (fun _=>hK) g hg (q,z.2)

theorem orderedFKAmbientWiredShellDyadic_occupancy_pair_probability_le (R : ℕ)
    (K : ℝ) (hK : 0≤K) (g : ℝ) (hg : 0<g) (z z' : OrderedFKDyadicIndex OrderedFKAmbientTag)
    (hd : z.1≠z'.1 ∨ orderedFKDyadicCutsApart z z') (q q' : OrderedRectBond (2*(R+1)) (2*(R+1))⊕Site (2*(R+1)+1))
    (hq : orderedFKCenteredTag (R+1) q=z.1) (hq' : orderedFKCenteredTag (R+1) q'=z'.1) :
    (orderedFKAmbientWiredShellDyadicLaw R K hK g hg).real
      {C|orderedFKAmbientDyadicOccupied z C∧orderedFKAmbientDyadicOccupied z' C}≤
      orderedFKAmbientDyadicLocalBound K g z * orderedFKAmbientDyadicLocalBound K g z' := by
  have hA : MeasurableSet {C|orderedFKAmbientDyadicOccupied z C∧orderedFKAmbientDyadicOccupied z' C} :=
    (orderedFKAmbientDyadicOccupied_measurable z).inter (orderedFKAmbientDyadicOccupied_measurable z')
  rw [orderedFKAmbientWiredShellDyadicLaw,measureReal_def,
    Measure.map_apply (orderedFKAmbientDyadicReadout_measurable (R+1)) hA]
  have hreg : orderedFKAmbientDyadicReadout (R+1) ⁻¹' {C|orderedFKAmbientDyadicOccupied z C∧
      orderedFKAmbientDyadicOccupied z' C} =
      {w|orderedFKMarkOccupies id w (q,z.2)∧orderedFKMarkOccupies id w (q',z'.2)} := by
    ext w
    exact (orderedFKAmbientDyadicOccupancy_read (R+1) w z q hq).and
      (orderedFKAmbientDyadicOccupancy_read (R+1) w z' q' hq')
  rw [hreg]
  unfold orderedFKAmbientDyadicLocalBound
  rw [orderedFKAmbientDyadicTagRate_read (R+1) K g z.1 q hq,orderedFKAmbientDyadicTagRate_read (R+1) K g z'.1 q' hq']
  exact orderedPhysicalFKWiredDyadic_occupancy_pair_probability_le orderedRectBondSrc orderedRectBondDst
    (orderedCenteredHaloPinned R (R+1)) (orderedCenteredHaloPinned_nonempty (Nat.lt_succ_self R))
    (fun _=>K) (fun _=>hK) g hg (q,z.2) (q',z'.2)
    (hd.imp (fun hn he=>hn (hq.symm.trans ((congrArg (orderedFKCenteredTag (R+1)) he).trans hq'))) id)


variable {K g : ℝ} {hK : 0≤K} {hg : 0<g}

private theorem orderedFK_wiredOccupancyCylinder_limit
    (μ : Measure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientWiredShellDyadicLaw R K hK g hg) μ)
    (D : Set OrderedFKAmbientDyadicCode) (hD : MeasurableSet D)
    (hF : OrderedFiniteRationalObservable (D.indicator (1 : OrderedFKAmbientDyadicCode→ℝ))) :
    Tendsto (fun R=>(orderedFKAmbientWiredShellDyadicLaw R K hK g hg).real D) atTop (𝓝 (μ.real D)) := by
  have h := orderedMultitimeCylinder_finiteObservable_tendsto _ _ hμ _ hF
  simp_rw [integral_indicator_one hD] at h
  exact h

theorem orderedFKAmbientWiredShellDyadic_limit_occupancy_le
    (μ : Measure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientWiredShellDyadicLaw R K hK g hg) μ)
    (z : OrderedFKDyadicIndex OrderedFKAmbientTag) :
    μ.real {C | orderedFKAmbientDyadicOccupied z C}≤orderedFKAmbientDyadicLocalBound K g z := by
  let D := {C : OrderedFKAmbientDyadicCode | orderedFKAmbientDyadicOccupied z C}
  have hD := orderedFKAmbientDyadicOccupied_measurable z
  have hF : OrderedFiniteRationalObservable (D.indicator (1 : OrderedFKAmbientDyadicCode→ℝ)) := by
    convert orderedFiniteRationalObservable_of_queries (fun _ : Unit=>z)
      (fun a=>if a ()= !(orderedFKAmbientIsDeath z.1) then (1:ℝ) else 0) using 1
    funext C
    by_cases h : C z= !(orderedFKAmbientIsDeath z.1) <;>
      simp [D,Set.indicator,orderedFKAmbientDyadicOccupied,h]
  apply le_of_tendsto (orderedFK_wiredOccupancyCylinder_limit μ hμ D hD hF)
  filter_upwards [orderedFKAmbientTag_eventually_fits_succ z.1] with R hR
  obtain ⟨q,hq⟩ := hR
  exact orderedFKAmbientWiredShellDyadic_occupancy_probability_le R K hK g hg z q hq

theorem orderedFKAmbientWiredShellDyadic_limit_occupancy_pair_le
    (μ : Measure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientWiredShellDyadicLaw R K hK g hg) μ)
    (z z' : OrderedFKDyadicIndex OrderedFKAmbientTag)
    (hd : z.1≠z'.1 ∨ orderedFKDyadicCutsApart z z') :
    μ.real {C | orderedFKAmbientDyadicOccupied z C∧orderedFKAmbientDyadicOccupied z' C}≤
      orderedFKAmbientDyadicLocalBound K g z*orderedFKAmbientDyadicLocalBound K g z' := by
  let D := {C : OrderedFKAmbientDyadicCode | orderedFKAmbientDyadicOccupied z C ∧ orderedFKAmbientDyadicOccupied z' C}
  have hD : MeasurableSet D := (orderedFKAmbientDyadicOccupied_measurable z).inter
    (orderedFKAmbientDyadicOccupied_measurable z')
  have hF : OrderedFiniteRationalObservable (D.indicator (1 : OrderedFKAmbientDyadicCode→ℝ)) := by
    let Q : Bool→OrderedFKDyadicIndex OrderedFKAmbientTag := fun t=>if t then z' else z
    convert orderedFiniteRationalObservable_of_queries Q
      (fun a=>if a false= !(orderedFKAmbientIsDeath z.1) ∧
        a true= !(orderedFKAmbientIsDeath z'.1) then (1:ℝ) else 0) using 1
    funext C
    by_cases h : C z= !(orderedFKAmbientIsDeath z.1) ∧ C z'= !(orderedFKAmbientIsDeath z'.1) <;>
      simp [D,Q,Set.indicator,orderedFKAmbientDyadicOccupied,h]
  apply le_of_tendsto (orderedFK_wiredOccupancyCylinder_limit μ hμ D hD hF)
  filter_upwards [orderedFKAmbientTag_eventually_fits_succ z.1,orderedFKAmbientTag_eventually_fits_succ z'.1]
    with R hR hR'
  obtain ⟨q,hq⟩ := hR
  obtain ⟨q',hq'⟩ := hR'
  exact orderedFKAmbientWiredShellDyadic_occupancy_pair_probability_le R K hK g hg z z' hd q q' hq hq'


theorem orderedFKAmbientWiredShellDyadic_limit_firstTwoMoments (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : Measure OrderedFKAmbientDyadicCode) [IsFiniteMeasure μ]
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientWiredShellDyadicLaw R K hK g hg) μ) :
    OrderedFKDyadicFirstTwoMoments orderedFKAmbientIsDeath μ
      (orderedFKAmbientDyadicNNRate K g hK hg.le) := by
  let r := orderedFKAmbientDyadicNNRate K g hK hg.le
  have hr (a : OrderedFKAmbientTag) : ((r a:ℝ≥0∞).toReal)=orderedFKAmbientDyadicTagRate K g a := by
    rfl
  constructor
  · intro a n i
    have hB : (r a:ℝ≥0∞)*orderedFKDyadicMassWidth n≠⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (orderedFKDyadicMassWidth_ne_top n)
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) hB).1
    rw [ENNReal.toReal_mul,hr,orderedFKDyadicMassWidth_toReal]
    exact orderedFKAmbientWiredShellDyadic_limit_occupancy_le μ hμ (a,n,i)
  · intro a b n i j hij
    have hₙ := orderedFKDyadicMassWidth_ne_top n
    have hB : (r a:ℝ≥0∞)*r b*orderedFKDyadicMassWidth n*orderedFKDyadicMassWidth n≠⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hₙ) hₙ
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) hB).1
    simp only [ENNReal.toReal_mul,hr,orderedFKDyadicMassWidth_toReal]
    have h := orderedFKAmbientWiredShellDyadic_limit_occupancy_pair_le μ hμ (a,n,i) (b,n,j)
      (orderedFKDyadic_sameLevel_differentCells a b n i j hij)
    unfold orderedFKAmbientDyadicLocalBound at h
    exact h.trans_eq (by ring)


end TFIMCKG
