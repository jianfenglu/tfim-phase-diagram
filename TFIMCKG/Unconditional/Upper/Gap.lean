module
public import TFIMCKG.OrderedFKWiredPairEnvelope
public import Mathlib.MeasureTheory.Measure.Real

/-! # Two arms and intrinsic connection

A fixed wired pair which fails at a larger window must lose one of its
two boundary hits. The cost of this change is controlled by the two
one-point probabilities. We first let the moving window grow and then
let the fixed window grow. -/

@[expose] public noncomputable section
namespace TFIMCKG.Upper
open Filter MeasureTheory Set
open scoped Classical Topology

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem pair_loss (μ : Measure Ω) [IsFiniteMeasure μ] (C A B : ℕ → Set Ω)
    (hC : Monotone C) (hA : Antitone A) (hB : Antitone B)
    {j n : ℕ} (h : j ≤ n) (ha : MeasurableSet (A n)) (hb : MeasurableSet (B n)) :
    μ.real (orderedFKWiredPairUpper C A B j) ≤ μ.real (orderedFKWiredPairUpper C A B n) +
      (μ.real (A j) - μ.real (A n)) + (μ.real (B j) - μ.real (B n)) := by
  have hs : orderedFKWiredPairUpper C A B j ⊆
      (orderedFKWiredPairUpper C A B n ∪ (A j \ A n)) ∪ (B j \ B n) := by
    rintro z (hz|⟨hx,hy⟩)
    · exact .inl (.inl (.inl (hC h hz)))
    by_cases hx' : z ∈ A n
    · by_cases hy' : z ∈ B n
      · exact .inl (.inl (.inr ⟨hx',hy'⟩))
      · exact .inr ⟨hy,hy'⟩
    · exact .inl (.inr ⟨hx,hx'⟩)
  rw [← measureReal_sdiff (hA h) ha, ← measureReal_sdiff (hB h) hb]
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_union_le _ _) _))

/-- The equality of the moving wired limit and the intrinsic connection
probability leaves no mass for two unconnected infinite arms. -/
theorem two_arms (μ : Measure Ω) [IsFiniteMeasure μ] (μs : ℕ → Measure Ω)
    [∀ n, IsFiniteMeasure (μs n)] (C A B : ℕ → Set Ω)
    (hMeas : ∀ n, MeasurableSet (C n) ∧ MeasurableSet (A n) ∧ MeasurableSet (B n))
    (hC : Monotone C) (hA : Antitone A) (hB : Antitone B)
    (hFix : ∀ j, Tendsto (fun n => (μs n).real (orderedFKWiredPairUpper C A B j)) atTop
      (𝓝 (μ.real (orderedFKWiredPairUpper C A B j))))
    (hFixA : ∀ j, Tendsto (fun n => (μs n).real (A j)) atTop (𝓝 (μ.real (A j))))
    (hFixB : ∀ j, Tendsto (fun n => (μs n).real (B j)) atTop (𝓝 (μ.real (B j))))
    (hMove : Tendsto (fun n => (μs n).real (orderedFKWiredPairUpper C A B n)) atTop
      (𝓝 (μ.real (⋃ n, C n))))
    (hMoveA : Tendsto (fun n => (μs n).real (A n)) atTop (𝓝 (μ.real (⋂ n, A n))))
    (hMoveB : Tendsto (fun n => (μs n).real (B n)) atTop (𝓝 (μ.real (⋂ n, B n)))) :
    ∀ᵐ z ∂μ, z ∈ (⋂ n, A n) → z ∈ (⋂ n, B n) → z ∈ (⋃ n, C n) := by
  let D := ((⋂ n, A n) ∩ (⋂ n, B n)) \ (⋃ n, C n)
  have hj (j : ℕ) :
      μ.real D ≤ μ.real (⋃ n, C n) + (μ.real (A j) - μ.real (⋂ n, A n)) +
        (μ.real (B j) - μ.real (⋂ n, B n)) - μ.real (C j) := by
    have hs : D ⊆ orderedFKWiredPairUpper C A B j \ C j := by
      rintro z ⟨⟨ha,hb⟩,hc⟩
      exact ⟨.inr ⟨mem_iInter.mp ha j,mem_iInter.mp hb j⟩,fun h => hc (mem_iUnion.mpr ⟨j,h⟩)⟩
    refine (measureReal_mono hs).trans ?_
    rw [measureReal_sdiff (show C j ⊆ orderedFKWiredPairUpper C A B j from subset_union_left)
      (hMeas j).1]
    refine sub_le_sub ?_ le_rfl
    refine le_of_tendsto_of_tendsto (hFix j)
      ((hMove.add ((hFixA j).sub hMoveA)).add ((hFixB j).sub hMoveB)) ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    exact pair_loss (μs n) C A B hC hA hB hn (hMeas n).2.1 (hMeas n).2.2
  have hc : Tendsto (fun j => μ.real (C j)) atTop (𝓝 (μ.real (⋃ n, C n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hC)
  have ha : Tendsto (fun j => μ.real (A j)) atTop (𝓝 (μ.real (⋂ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop
      (fun n => (hMeas n).2.1.nullMeasurableSet) hA ⟨0,measure_ne_top μ _⟩)
  have hb : Tendsto (fun j => μ.real (B j)) atTop (𝓝 (μ.real (⋂ n, B n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop
      (fun n => (hMeas n).2.2.nullMeasurableSet) hB ⟨0,measure_ne_top μ _⟩)
  have hz : μ.real D ≤ 0 := by
    have h := le_of_tendsto_of_tendsto tendsto_const_nhds
      (((tendsto_const_nhds.add (ha.sub tendsto_const_nhds)).add (hb.sub tendsto_const_nhds)).sub hc)
      (Eventually.of_forall hj)
    simpa only [sub_self,add_zero] using h
  have hnull : μ D = 0 := (measureReal_eq_zero_iff (measure_ne_top μ D)).mp
    (le_antisymm hz measureReal_nonneg)
  apply ae_iff.mpr
  refine measure_mono_null ?_ hnull
  intro z hz
  simp only [mem_ofPred_eq, not_forall] at hz
  obtain ⟨ha,hb,hc⟩ := hz
  exact ⟨⟨ha,hb⟩,hc⟩

end TFIMCKG.Upper
