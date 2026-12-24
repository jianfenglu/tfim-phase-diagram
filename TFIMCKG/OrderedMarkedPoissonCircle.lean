module

public import TFIMCKG.OrderedCommonTimeCircle
public import Mathlib.MeasureTheory.Measure.Prod

/-! One common marked Poisson process for all spatial, temporal and ghost
event types. Chronology is carried by the very same real marks on every mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def poissonTagLaw (p : I → ℝ≥0) : Measure I :=
  Measure.sum (fun i => (p i : ℝ≥0∞) • Measure.dirac i)

omit [Fintype I] in
theorem poissonTagLaw_singleton (p : I → ℝ≥0) (i : I) : poissonTagLaw p {i} = p i := by
  unfold poissonTagLaw
  exact Measure.sum_smul_dirac_singleton

omit [MeasurableSingletonClass I] in
private theorem poissonTagLaw_prob (p : I → ℝ≥0) (hp : ∑ i, p i = 1) :
    IsProbabilityMeasure (poissonTagLaw p) := by
  refine ⟨?_⟩
  rw [poissonTagLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp_rw [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  exact_mod_cast hp

/-- The common probability space has Poisson total count, independent
uniform event times, and independent type labels with masses p. -/
def markedPoissonCircleLaw (r : ℝ≥0) (p : I → ℝ≥0) : Measure (PoissonIIDMarks (I × ℝ)) :=
  poissonIIDMarkLaw r ((poissonTagLaw p).prod halfOpenCircleVolume)

def markedPoissonCircleCell (M : ℕ) (z : I × ℝ) : I × Fin (M+1) :=
  (z.1,halfOpenCircleCell M z.2)

omit [Fintype I] [MeasurableSingletonClass I] in
theorem markedPoissonCircleCell_measurable (M : ℕ) :
    Measurable (markedPoissonCircleCell (I := I) M) :=
  measurable_fst.prodMk ((halfOpenCircleCell_measurable M).comp measurable_snd)

theorem markedPoissonCircleCell_mass (M : ℕ) (p : I → ℝ≥0) (hp : ∑ i, p i = 1)
    (c : I × Fin (M+1)) :
    (((poissonTagLaw p).prod halfOpenCircleVolume).map (markedPoissonCircleCell M)).real {c} =
      (p c.1 : ℝ) / ((M:ℝ)+1) := by
  let _ : IsProbabilityMeasure (poissonTagLaw p) := poissonTagLaw_prob p hp
  have he : (markedPoissonCircleCell M) ⁻¹' ({c} : Set (I × Fin (M+1))) =
      ({c.1} : Set I) ×ˢ (halfOpenCircleCell M ⁻¹' {c.2}) := by
    ext z
    simp [markedPoissonCircleCell,Prod.ext_iff]
  rw [measureReal_def,Measure.map_apply (markedPoissonCircleCell_measurable M)
    (measurableSet_singleton c),he,Measure.prod_prod,ENNReal.toReal_mul,poissonTagLaw_singleton]
  rw [← measureReal_def,← show (halfOpenCircleVolume.map (halfOpenCircleCell M)).real {c.2} =
      halfOpenCircleVolume.real (halfOpenCircleCell M ⁻¹' {c.2}) by
        rw [measureReal_def,measureReal_def,Measure.map_apply (halfOpenCircleCell_measurable M)
          (measurableSet_singleton c.2)],halfOpenCircleCell_mass]
  simp [div_eq_mul_inv]

/-- The joint cell counts on the *same* marked process are independent
Poissons of the expected rates r·p(type)/(M+1) for each mesh. Thus
temporal, spatial and ghost point marks need not be separately coupled. -/
theorem markedPoissonCircle_counts_hasLaw (r : ℝ≥0) (p : I → ℝ≥0)
    (hp : ∑ i, p i = 1) (M : ℕ) :
    HasLaw
      (fun z : PoissonIIDMarks (I × ℝ) =>
        markAllocationCounts z.1 (markedPoissonCircleCell M ∘ z.2))
      (Measure.pi (fun c : I × Fin (M+1) => poissonMeasure (r * p c.1 / ((M:ℝ≥0)+1))))
      (markedPoissonCircleLaw r p) := by
  let _ : IsProbabilityMeasure (poissonTagLaw p) := poissonTagLaw_prob p hp
  let q := fun c : I × Fin (M+1) => p c.1 / ((M:ℝ≥0)+1)
  have hq : ∑ c, q c = 1 := by
    rw [Fintype.sum_prod_type]
    trans ∑ i, p i
    · apply Finset.sum_congr rfl
      intro i _
      have h₀ : (M:ℝ≥0)+1 ≠ 0 := by positivity
      simp [q,nsmul_eq_mul,div_eq_mul_inv,h₀,mul_comm,mul_left_comm]
    · exact hp
  have hq2 (c : I × Fin (M+1)) :
      (((poissonTagLaw p).prod halfOpenCircleVolume).map (markedPoissonCircleCell M)).real {c} =
        (q c:ℝ) := by
    simpa [q] using markedPoissonCircleCell_mass M p hp c
  simpa [q,markedPoissonCircleLaw,mul_div_assoc] using
    poissonIIDMarkCounts_hasLaw r ((poissonTagLaw p).prod halfOpenCircleVolume)
      (markedPoissonCircleCell M) (markedPoissonCircleCell_measurable M) q hq hq2

omit [MeasurableSingletonClass I] in
/-- On the common marked process, ignoring labels leaves the exact
homogeneous time-count law, at every resolution. -/
theorem markedPoissonCircle_timeCounts_hasLaw (r : ℝ≥0) (p : I → ℝ≥0)
    (hp : ∑ i, p i = 1) (M : ℕ) :
    HasLaw
      (fun z : PoissonIIDMarks (I × ℝ) =>
        markAllocationCounts z.1 ((halfOpenCircleCell M ∘ Prod.snd) ∘ z.2))
      (Measure.pi (fun _ : Fin (M+1) => poissonMeasure (r / ((M:ℝ≥0)+1))))
      (markedPoissonCircleLaw r p) := by
  let _ : IsProbabilityMeasure (poissonTagLaw p) := poissonTagLaw_prob p hp
  let c : I × ℝ → Fin (M+1) := halfOpenCircleCell M ∘ Prod.snd
  have hc : Measurable c := (halfOpenCircleCell_measurable M).comp measurable_snd
  let q := fun _ : Fin (M+1) => (1:ℝ≥0)/((M:ℝ≥0)+1)
  have hs : ∑ i, q i = 1 := by simp [q,nsmul_eq_mul]
  have hmap : ((poissonTagLaw p).prod halfOpenCircleVolume).map c =
      halfOpenCircleVolume.map (halfOpenCircleCell M) := by
    unfold c
    rw [← Measure.map_map (halfOpenCircleCell_measurable M) measurable_snd,
      Measure.map_snd_prod,measure_univ,one_smul]
  have hq (i : Fin (M+1)) : (((poissonTagLaw p).prod halfOpenCircleVolume).map c).real {i} = (q i:ℝ) := by
    rw [hmap]
    simpa [q] using halfOpenCircleCell_mass M i
  simpa [q,c,markedPoissonCircleLaw,div_eq_mul_inv,mul_assoc] using
    poissonIIDMarkCounts_hasLaw r ((poissonTagLaw p).prod halfOpenCircleVolume) c hc q hs hq

omit [MeasurableSingletonClass I] in
/-- Distinct typed marks almost surely have distinct times. This follows
from the quantitative all-mark same-bin estimate, not a formal appeal to
ignoring temporal collisions. -/
theorem markedPoissonCircle_ae_timeDistinct (r : ℝ≥0) (p : I → ℝ≥0)
    (hp : ∑ i, p i = 1) :
    ∀ᵐ z ∂markedPoissonCircleLaw r p, Function.Injective (fun i : Fin z.1 => (z.2 i).2) := by
  classical
  let _ : IsProbabilityMeasure (poissonTagLaw p) := poissonTagLaw_prob p hp
  let μ := markedPoissonCircleLaw r p
  let _ : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (poissonIIDMarkLaw r ((poissonTagLaw p).prod halfOpenCircleVolume)))
  let bad : Set (PoissonIIDMarks (I × ℝ)) :=
    {z | ¬ Function.Injective (fun i : Fin z.1 => (z.2 i).2)}
  have hbound (M : ℕ) : μ.real bad ≤ (r:ℝ)^2/(M+1:ℕ) := by
    let c : I × ℝ → Fin (M+1) := halfOpenCircleCell M ∘ Prod.snd
    let f := fun z : PoissonIIDMarks (I × ℝ) => markAllocationCounts z.1 (c ∘ z.2)
    let f' := fun j : Fin (M+1) => fun z : PoissonIIDMarks (I × ℝ) => f z j
    have hh : Measurable f := by
      apply (measurable_markList_iff f).mpr
      intro n
      exact (measurable_of_countable (markAllocationCounts n)).comp
        (Measurable.of_eval fun i => ((halfOpenCircleCell_measurable M).comp measurable_snd).comp
          (measurable_pi_apply i))
    have hmeas (j : Fin (M+1)) : Measurable (f' j) := (measurable_pi_apply j).comp hh
    have hlaw (j : Fin (M+1)) :
        μ.map (f' j) = poissonMeasure (r/((M+1:ℕ):ℝ≥0)) := by
      change μ.map ((fun a : Fin (M+1) → ℕ => a j) ∘ f) = _
      rw [← Measure.map_map (measurable_pi_apply j) hh,
        (markedPoissonCircle_timeCounts_hasLaw r p hp M).map_eq]
      have h := (measurePreserving_eval (fun _ : Fin (M+1) =>
        poissonMeasure (r / ((M:ℝ≥0)+1))) j).map_eq
      simpa using h
    have hsub : bad ⊆ {z | ∃ j, 2 ≤ f' j z} := by
      intro z hz
      obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hz
      let a : Fin (M+1) := c (z.2 i)
      refine ⟨a,?_⟩
      change 2 ≤ markAllocationCounts z.1 (c ∘ z.2) a
      unfold markAllocationCounts
      rw [Nat.succ_le_iff]
      apply Finset.one_lt_card.mpr
      refine ⟨i,by simp [a],j,?_,hne⟩
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
      dsimp [a,c]
      exact congrArg (halfOpenCircleCell M) hij.symm
    exact (measureReal_mono hsub).trans
      (poissonCircle_collision_le μ r (M+1) (by omega) f' hmeas hlaw)
  have hlim : Tendsto (fun M : ℕ => (r:ℝ)^2/(M+1:ℕ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,Nat.cast_add,Nat.cast_one,one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((r:ℝ)^2)
  have hz : μ.real bad = 0 := le_antisymm
    (ge_of_tendsto hlim (Eventually.of_forall hbound)) measureReal_nonneg
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz)

omit [MeasurableSingletonClass I] in
/-- Every realized time belongs to the literal half-open circle and
avoids any prescribed finite collection of observation times. The latter
may therefore be inserted as dummy phase marks without ambiguity. -/
theorem markedPoissonCircle_ae_timeSupport (r : ℝ≥0) (p : I → ℝ≥0)
    (hp : ∑ i, p i = 1) (Q : Finset ℝ) :
    ∀ᵐ z ∂markedPoissonCircleLaw r p, ∀ i : Fin z.1,
      (z.2 i).2 ∈ Set.Ico (0:ℝ) 1 ∧ (z.2 i).2 ∉ Q := by
  let _ : IsProbabilityMeasure (poissonTagLaw p) := poissonTagLaw_prob p hp
  let V := (poissonTagLaw p).prod halfOpenCircleVolume
  let P := fun x : I × ℝ => x.2 ∈ Set.Ico (0:ℝ) 1 ∧ x.2 ∉ Q
  have hm : MeasurableSet {x | P x} := by
    exact measurable_snd ((measurableSet_Ico (a := (0:ℝ)) (b := 1)).inter Q.finite_toSet.measurableSet.compl)
  have ht : ∀ᵐ t ∂halfOpenCircleVolume, t ∈ Set.Ico (0:ℝ) 1 ∧ t ∉ Q := by
    have hm₀ : ∀ᵐ t ∂halfOpenCircleVolume, t ∈ Set.Ico (0:ℝ) 1 :=
      ae_restrict_mem measurableSet_Ico
    have hm₁ : ∀ᵐ t ∂halfOpenCircleVolume, t ∉ Q := by
      apply ae_iff.mpr
      have hnull : volume (Q : Set ℝ) = 0 := Q.finite_toSet.countable.measure_zero volume
      have hle : halfOpenCircleVolume (Q : Set ℝ) ≤ volume (Q : Set ℝ) := Measure.restrict_le_self _
      simpa using le_antisymm (hle.trans_eq hnull) bot_le
    exact hm₀.and hm₁
  have hae : ∀ᵐ x ∂V, P x := by
    change ∀ᵐ x : I × ℝ ∂V, x.2 ∈ Set.Ico (0:ℝ) 1 ∧ x.2 ∉ Q
    apply ae_of_ae_map (p := fun t : ℝ => t ∈ Set.Ico 0 1 ∧ t ∉ Q) measurable_snd.aemeasurable
    rw [show V.map Prod.snd = halfOpenCircleVolume by
      unfold V
      rw [Measure.map_snd_prod,measure_univ,one_smul]]
    exact ht
  exact poissonIID_ae_allMarks r V P hm hae

end TFIMCKG
