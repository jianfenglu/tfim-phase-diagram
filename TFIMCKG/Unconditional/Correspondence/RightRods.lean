module

public import TFIMCKG.NewResults.Rods.HeatBath
import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# The right-continuous realization of the trajectory heat bath

Each marked sample has two readouts. They agree off its finite set of
mark times, so their integrated actions coincide. For every fixed finite
set of observations, the two restrictions coincide almost surely.
The generating cylinders determine the full path laws.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

section Path

variable {V : Type} [DecidableEq V]

/-- Counts marks at site `x` through time `t`, including marks at `t`. -/
def rodRightCount (z : PoissonIIDMarks (V × ℝ)) (x : V) (t : ℝ) : ℕ :=
  ∑ i : Fin z.1, if (z.2 i).1 = x ∧ (z.2 i).2 ≤ t then 1 else 0

/-- The sign after applying every flip through the observation time. -/
def rodRightPath (w : OrderedPoissonWorldlineSample V) (x : V) (t : ℝ) : Bool :=
  if rodRightCount w.2 x t % 2 = 0 then w.1 x else !(w.1 x)

theorem spin_rodRightPath (w : OrderedPoissonWorldlineSample V) (x : V) (t : ℝ) :
    spin (rodRightPath w x t) = spin (w.1 x) * (-1) ^ rodRightCount w.2 x t := by
  simp only [rodRightPath, neg_one_pow_eq_ite, Nat.even_iff]
  split <;> simp [spin_not]

theorem rodRightPath_continuousWithinAt (w : OrderedPoissonWorldlineSample V)
    (x : V) (t : ℝ) : ContinuousWithinAt (rodRightPath w x) (Set.Ici t) t := by
  have h (i : Fin w.2.1) :
      ∀ᶠ s in 𝓝[≥] t, (w.2.2 i).2 ≤ s ↔ (w.2.2 i).2 ≤ t := by
    rcases le_or_gt (w.2.2 i).2 t with hi | hi
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact iff_of_true (hi.trans hs) hi
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hi)] with s hs
      exact iff_of_false (not_le.mpr hs) (not_le.mpr hi)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_all.mpr h] with s hs
  have he : rodRightCount w.2 x s = rodRightCount w.2 x t := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [hs i]
  simp only [rodRightPath, he]

theorem rodRightPath_eq_of_no_mark (w : OrderedPoissonWorldlineSample V) (t : ℝ)
    (ht : ∀ i, (w.2.2 i).2 ≠ t) (x : V) :
    rodRightPath w x t = orderedPoissonWorldlinePath w x t := by
  have he : rodRightCount w.2 x t = orderedWorldlinePrefixCount w.2 x t := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [le_iff_lt_or_eq, ht i, or_false]
  simp only [rodRightPath, orderedPoissonWorldlinePath, he]

/-- The exceptional times for a given sample are contained in its finite mark list. -/
theorem rodRightPath_ae_time (w : OrderedPoissonWorldlineSample V) :
    ∀ᵐ t : ℝ, ∀ x, rodRightPath w x t = orderedPoissonWorldlinePath w x t := by
  have h : ∀ᵐ t : ℝ, ∀ i, (w.2.2 i).2 ≠ t := by
    apply ae_all_iff.mpr
    intro i
    apply ae_iff.mpr
    simp only [not_not, Set.ofPred_eq_eq_singleton']
    exact measure_singleton _
  exact h.mono (fun t ht => rodRightPath_eq_of_no_mark w t ht)

theorem rodRightPath_spin_finiteJump [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (w : OrderedPoissonWorldlineSample V) (x : V) :
    OrderedFiniteJump (fun t => spin (rodRightPath w x t)) := by
  obtain ⟨S, hS⟩ := orderedPoissonWorldline_spin_finiteJump w x
  let T := Finset.univ.image (fun i => (w.2.2 i).2)
  have he (t : ℝ) (ht : t ∉ T) : rodRightPath w x t = orderedPoissonWorldlinePath w x t :=
    rodRightPath_eq_of_no_mark w t (fun i hi =>
      ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)) x
  refine ⟨S ∪ T, fun t ht => ?_⟩
  obtain ⟨hs, ht⟩ := not_or.mp (mt Finset.mem_union.mpr ht)
  filter_upwards [T.isClosed.isOpen_compl.mem_nhds ht, hS t hs] with s hst h
  exact (congrArg spin (he s hst)).trans (h.trans (congrArg spin (he t ht).symm))

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem rodRightCount_measurable (x : V) (t : ℝ) :
    Measurable (fun z : PoissonIIDMarks (V × ℝ) => rodRightCount z x t) := by
  apply (measurable_markList_iff _).mpr
  intro n
  change Measurable (fun z : Fin n → V × ℝ =>
    ∑ i, if (z i).1 = x ∧ (z i).2 ≤ t then (1 : ℕ) else 0)
  apply Finset.measurable_sum
  intro i _
  refine Measurable.ite ?_ measurable_const measurable_const
  have hm : Measurable (fun z : Fin n → V × ℝ => (z i).2) :=
    measurable_snd.comp (measurable_pi_apply i)
  exact ((measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton x)).inter
    (measurableSet_le hm (measurable_const (a := t)))

theorem rodRightRead_measurable :
    Measurable (orderedWorldlineRealRead ∘ rodRightPath (V := V)) := by
  apply Measurable.of_eval
  intro z
  change Measurable (fun w : OrderedPoissonWorldlineSample V => rodRightPath w z.1 z.2.val)
  unfold rodRightPath
  apply Measurable.ite
  · exact ((measurable_of_countable (fun n : ℕ => n % 2)).comp
      ((rodRightCount_measurable z.1 z.2.val).comp measurable_snd)) (measurableSet_singleton 0)
  · exact (measurable_pi_apply z.1).comp measurable_fst
  · exact (measurable_of_countable Bool.not).comp ((measurable_pi_apply z.1).comp measurable_fst)

end Path

section Physical

variable {L : ℕ} (b : Boundary) (K : ℝ) (g : ℝ≥0)

/-- Changing the mark convention preserves the actual integrated spatial action
on every sample, including those with coinciding marks. -/
theorem rodAction_eq_rightPath (w : OrderedPoissonWorldlineSample (Site L)) :
    rodAction L b K w =
      orderedWorldlineSignedEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
        (Empty.elim : Empty → Site L) K (rodRightPath w) Empty.elim := by
  simp only [rodAction, orderedWorldlineSignedEnergy, Fintype.sum_empty, add_zero]
  apply congrArg (K * ·)
  apply Finset.sum_congr rfl
  intro e _
  apply intervalIntegral.integral_congr_ae
  filter_upwards [rodRightPath_ae_time w] with t ht
  intro _
  simp only [ht]

/-- A measurable version of the integrated action on the product space,
evaluated on every realization of the right-continuous readout. -/
theorem rodAction_eq_rightRead (hL : 0 < L) :
    rodAction L b K =
      orderedRationalWorldlineEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
        (Empty.elim : Empty → Site L) K Empty.elim ∘
        orderedWorldlineRationalFromReal ∘ orderedWorldlineRealRead ∘ rodRightPath := by
  let _ : NeZero L := ⟨hL.ne'⟩
  funext w
  rw [rodAction_eq_rightPath]
  exact (orderedRationalWorldlineEnergy_read (spinSpatialSrc (L := L) (b := b))
    spinSpatialDst (Empty.elim : Empty → Site L) K Empty.elim (rodRightPath w)
    (rodRightPath_spin_finiteJump w) (fun h : Empty => h.elim)).symm

/-- On the Gibbs-marked sample all marks lie in the physical interval and
avoid any one prescribed finite family of times. The parity condition holds
simultaneously at every site. -/
theorem rodMarkedMeasure_ae_avoids (hL : 0 < L) (Q : Finset ℝ) :
    ∀ᵐ w ∂rodMarkedMeasure L b K g,
      (∀ i, (w.2.2 i).2 ∈ Set.Ico (0 : ℝ) 1 ∧ (w.2.2 i).2 ∉ Q) ∧
        w ∈ orderedPoissonWorldlineCloses := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let r := orderedUniformPoissonRate (Site L) g
  let p := orderedUniformPoissonTag (Site L)
  let ν := orderedPoissonWorldlineRaw r p
  let C := orderedPoissonWorldlineCloses (V := Site L)
  have hraw : ∀ᵐ w ∂ν, ∀ i, (w.2.2 i).2 ∈ Set.Ico (0 : ℝ) 1 ∧ (w.2.2 i).2 ∉ Q :=
    (Measure.quasiMeasurePreserving_snd (μ := orderedFairWorldlineSigns (Site L))
      (ν := markedPoissonCircleLaw r p)).tendsto_ae.eventually
        (markedPoissonCircle_ae_timeSupport r p (orderedUniformPoissonTag_sum (Site L)) Q)
  unfold rodMarkedMeasure orderedNormalizedGibbsWeight
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (hraw.filter_mono (cond_absolutelyContinuous (μ := ν) (s := C)).ae_le).and
    (ae_cond_mem orderedPoissonWorldlineCloses_measurable)

/-- The count starts at zero and ends at an even number on all rods. -/
theorem rodRightCount_ae_endpoints (hL : 0 < L) :
    ∀ᵐ w ∂rodMarkedMeasure L b K g, ∀ x,
      rodRightCount w.2 x 0 = 0 ∧ rodRightCount w.2 x 1 % 2 = 0 := by
  filter_upwards [rodMarkedMeasure_ae_avoids b K g hL {0}] with w hw
  intro x
  constructor
  · apply Finset.sum_eq_zero
    intro i _
    have hpos : 0 < (w.2.2 i).2 := lt_of_le_of_ne (hw.1 i).1.1
      (Ne.symm fun h => (hw.1 i).2 (Finset.mem_singleton.mpr h))
    exact ite_eq_right fun h => hpos.not_ge h.2
  · have he : rodRightCount w.2 x 1 = orderedWorldlinePrefixCount w.2 x 1 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [(hw.1 i).1.2, (hw.1 i).1.2.le]
    rw [he]
    exact hw.2 x

/-- Almost surely the right-continuous spin paths close at all sites. -/
theorem rodRightPath_ae_periodic (hL : 0 < L) :
    ∀ᵐ w ∂rodMarkedMeasure L b K g, ∀ x, rodRightPath w x 1 = rodRightPath w x 0 := by
  filter_upwards [rodRightCount_ae_endpoints b K g hL] with w hw
  intro x
  simp [rodRightPath, (hw x).1, (hw x).2]

/-- The paths in the real-time chart, restricted to the actual unit interval,
are right-continuous at every point and have matching endpoints. -/
theorem rodRightRead_ae_regular (hL : 0 < L) :
    ∀ᵐ w ∂rodMarkedMeasure L b K g, ∀ x,
      let f := fun t : OrderedUnitWorldlineTime => orderedWorldlineRealRead (rodRightPath w) (x, t)
      (∀ t, ContinuousWithinAt f (Set.Ici t) t) ∧
        f ⟨1, zero_le_one, le_rfl⟩ = f ⟨0, le_rfl, zero_le_one⟩ := by
  filter_upwards [rodRightPath_ae_periodic b K g hL] with w hw
  intro x
  refine ⟨fun t => ?_, hw x⟩
  exact (rodRightPath_continuousWithinAt w x t.val).comp
    continuous_subtype_val.continuousWithinAt (fun _ hs => hs)

/-- Only the finite list of observation times in the chosen restriction
needs to be avoided. -/
theorem rodRightRead_restrict_ae_eq (hL : 0 < L)
    (S : Finset (Site L × OrderedUnitWorldlineTime)) :
    ∀ᵐ w ∂rodMarkedMeasure L b K g,
      S.restrict (orderedWorldlineRealRead (rodRightPath w)) =
        S.restrict (orderedWorldlineRealRead (orderedPoissonWorldlinePath w)) := by
  let Q := S.image (fun z => z.2.val)
  filter_upwards [rodMarkedMeasure_ae_avoids b K g hL Q] with w hw
  funext z
  exact rodRightPath_eq_of_no_mark w z.val.2.val (fun i hi =>
    (hw.1 i).2 (Finset.mem_image.mpr ⟨z.val, z.property, hi.symm⟩)) z.val.1

/-- The right-continuous readout has exactly the trajectory law used for
the heat bath, on the entire product sigma algebra. -/
theorem rodMarkedMeasure_map_rightRead (hL : 0 < L) :
    (rodMarkedMeasure L b K g).map (orderedWorldlineRealRead ∘ rodRightPath) =
      rodMeasure L b K g := by
  let _ := rodMarkedMeasure_isProbability b K g hL
  let _ := rodMeasure_isProbability b K g hL
  let _ : IsProbabilityMeasure
      ((rodMarkedMeasure L b K g).map (orderedWorldlineRealRead ∘ rodRightPath)) :=
    (Measure.isProbabilityMeasure_map_iff rodRightRead_measurable.aemeasurable).mpr inferInstance
  refine ext_of_generate_finite
    (measurableCylinders (fun _ : Site L × OrderedUnitWorldlineTime => Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun D hD => ?_) (by simp)
  have hm := MeasurableSet.of_mem_measurableCylinders hD
  rw [rodMeasure, Measure.map_apply rodRightRead_measurable hm,
    Measure.map_apply rodRead_measurable hm]
  obtain ⟨S, C, _, rfl⟩ := (mem_measurableCylinders _).mp hD
  apply measure_congr
  filter_upwards [rodRightRead_restrict_ae_eq b K g hL S] with w hw
  exact congrArg (· ∈ C) hw

/-- A direct description of the heat-bath measure as the normalized
Gibbs tilt of the right-continuous Poisson reference law. -/
theorem rodMeasure_eq_rightGibbsWeight (hL : 0 < L) :
    rodMeasure L b K g = orderedNormalizedGibbsWeight
      ((orderedUniformPoissonWorldline (Site L) g).map
        (orderedWorldlineRealRead ∘ rodRightPath))
      (orderedRationalWorldlineEnergy (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
        (Empty.elim : Empty → Site L) K Empty.elim ∘ orderedWorldlineRationalFromReal) := by
  rw [← rodMarkedMeasure_map_rightRead b K g hL, rodMarkedMeasure, rodAction_eq_rightRead b K hL]
  have hm := (orderedRationalWorldlineEnergy_measurable
    (spinSpatialSrc (L := L) (b := b)) spinSpatialDst
    (Empty.elim : Empty → Site L) K Empty.elim).comp
      orderedWorldlineRationalFromReal_measurable
  rw [← orderedNormalizedGibbsWeight_map _ _ rodRightRead_measurable _ hm, Function.comp_assoc]

end Physical

end TFIMCKG
