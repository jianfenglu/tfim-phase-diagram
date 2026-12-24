module
public import TFIMCKG.OrderedPeriodicPoissonCommonCylinders

/-! Exact many-rod unweighted reference-law theorem, on the actual
continuum Poisson sample with one instantiated closure event. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators NNReal ENNReal

variable {V E : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V]
variable [MeasurableSingletonClass V] [Nonempty V] [Fintype E]

private theorem orderedCycleMarks_prob (r : ℝ≥0) (p : V→ℝ≥0) (hp : ∑ x,p x=1) :
    IsProbabilityMeasure (markedPoissonCircleLaw r p) := by
  let _ : IsProbabilityMeasure (poissonTagLaw p) := by
    refine ⟨?_⟩
    rw [poissonTagLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp_rw [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    exact_mod_cast hp
  unfold markedPoissonCircleLaw
  infer_instance

private theorem orderedCycleParitySet_real_mass (M : ℕ) (g : ℝ≥0)
    (a : SpinConfig (GraphFKVertex V M)) :
    (Measure.pi (fun _ : GraphFKVertex V M => poissonMeasure g)).real (orderedCycleParitySet M a) =
      ∏ z : GraphFKVertex V M, orderedPoissonParityValue g (a z) (a (z.1,z.2+1)) := by
  let S (z : GraphFKVertex V M) : Set ℕ :=
    {n | n%2=(if a z=a (z.1,z.2+1) then 0 else 1)}
  have hS : orderedCycleParitySet M a = Set.pi Set.univ S := by ext n; simp [orderedCycleParitySet,S]
  rw [hS,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro z _
  have hm : MeasurableSet (S z) := (Set.to_countable _).measurableSet
  rw [← measureReal_def,← integral_indicator_one hm]
  apply integral_congr_ae
  exact ae_of_all _ (fun n=>by
    by_cases hn : n ∈ S z <;> simp_all [S,orderedPoissonParityValue,Set.indicator])

theorem orderedPoissonWorldlineRaw_closed_cylinder (M : ℕ) (r : ℝ≥0) (p : V→ℝ≥0)
    (hp : ∑ x,p x=1) (g : ℝ≥0) (hr : ∀ x,r*p x=g)
    (a : SpinConfig (GraphFKVertex V M)) :
    (orderedPoissonWorldlineRaw r p).real
      (orderedWorldlineRead orderedPoissonWorldlinePath M ⁻¹' {a} ∩ orderedPoissonWorldlineCloses) =
    orderedPeriodicPoissonCylinderMass M (g/((M:ℝ≥0)+1)) a := by
  let μ := markedPoissonCircleLaw r p
  let η := orderedFairWorldlineSigns V
  let _ : IsProbabilityMeasure μ := orderedCycleMarks_prob r p hp
  let C := orderedCycleRawCounts (V:=V) M
  let P := orderedCycleParitySet M a
  have hmarks : ∀ᵐ z ∂μ, ∀ i : Fin z.1, (z.2 i).2 ∈ Set.Ico (0:ℝ) 1 := by
    filter_upwards [markedPoissonCircle_ae_timeSupport r p hp ∅] with z hz
    exact fun i => (hz i).1
  have hs : ∀ᵐ w ∂η.prod μ, ∀ i : Fin w.2.1, (w.2.2 i).2 ∈ Set.Ico (0:ℝ) 1 := by
    apply ae_of_ae_map (p:=fun (z : PoissonIIDMarks (V×ℝ)) => ∀ i : Fin z.1, (z.2 i).2 ∈ Set.Ico (0:ℝ) 1)
      measurable_snd.aemeasurable
    simpa only [Measure.map_snd_prod,measure_univ,one_smul] using hmarks
  have he :
      orderedWorldlineRead orderedPoissonWorldlinePath M ⁻¹' {a} ∩ orderedPoissonWorldlineCloses
        =ᵐ[η.prod μ] ({(fun x=>a (x,0))} : Set (V→Bool)) ×ˢ (C ⁻¹' P) := by
    filter_upwards [hs] with w hw
    exact propext (orderedCycleRead_close_iff M w hw a)
  change (η.prod μ).real _ = _
  rw [measureReal_congr he,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,
    ← measureReal_def, orderedFairWorldlineSigns_singleton,← measureReal_def]
  have hLaw : HasLaw C (Measure.pi (fun _ : GraphFKVertex V M=>poissonMeasure (g/((M:ℝ≥0)+1)))) μ := by
    change HasLaw (fun z : PoissonIIDMarks (V×ℝ) =>
      markAllocationCounts z.1 (markedPoissonCircleCell M ∘ z.2))
      (Measure.pi (fun _ : V × Fin (M+1) => poissonMeasure (g/((M:ℝ≥0)+1)))) μ
    simpa only [μ,hr] using markedPoissonCircle_counts_hasLaw r p hp M
  have hP : MeasurableSet P := (Set.to_countable _).measurableSet
  rw [← map_measureReal_apply_of_aemeasurable hLaw.aemeasurable hP,hLaw.map_eq,
    orderedCycleParitySet_real_mass]
  rfl

theorem orderedPoissonWorldlineBridge_isProbability
    (r : ℝ≥0) (p : V→ℝ≥0) (hp : ∑ x,p x=1)
    (g : ℝ≥0) (hr : ∀ x,r*p x=g) :
    IsProbabilityMeasure (orderedPoissonWorldlineBridge r p) := by
  let ν := orderedPoissonWorldlineRaw r p
  let _ : IsProbabilityMeasure (markedPoissonCircleLaw r p) := orderedCycleMarks_prob r p hp
  let _ : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure ((orderedFairWorldlineSigns V).prod (markedPoissonCircleLaw r p)))
  apply ProbabilityTheory.cond_isProbabilityMeasure
  intro h
  let a : SpinConfig (GraphFKVertex V 0) := fun _=>true
  have hzero : ν (orderedWorldlineRead orderedPoissonWorldlinePath 0 ⁻¹' {a} ∩ orderedPoissonWorldlineCloses)=0 :=
    le_antisymm (h ▸ measure_mono Set.inter_subset_right) bot_le
  have hc := orderedPoissonWorldlineRaw_closed_cylinder 0 r p hp g hr a
  have hz' : ν.real (orderedWorldlineRead orderedPoissonWorldlinePath 0 ⁻¹' {a} ∩
      orderedPoissonWorldlineCloses)=0 := by
    rw [measureReal_def,hzero,ENNReal.toReal_zero]
  have hc' := hc.symm.trans hz'
  have hpos : 0<orderedPeriodicPoissonCylinderMass 0 (g/((0:ℝ≥0)+1)) a := by
    unfold orderedPeriodicPoissonCylinderMass
    apply mul_pos (pow_pos (by norm_num) _)
    apply Finset.prod_pos
    intro z _
    rw [orderedPoissonParityValue_transfer]
    exact mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  exact hpos.ne' (by simpa only [Nat.cast_zero] using hc')

/-- The physical common Poisson bridge supplies the previously exposed
unweighted reference-law premise, with no per-resolution resampling. -/
theorem orderedWorldlineUnweightedMeshRegistration_actualPoisson
    (s d : E→V) (r : ℝ≥0) (p : V→ℝ≥0) (hp : ∑ x,p x=1)
    (g : ℝ≥0) (hr : ∀ x,r*p x=g) (hg : 0<(g:ℝ)) :
    OrderedWorldlineUnweightedMeshRegistration (orderedPoissonWorldlineBridge r p)
      orderedPoissonWorldlinePath s d (g:ℝ) := by
  let _ : IsProbabilityMeasure (markedPoissonCircleLaw r p) := orderedCycleMarks_prob r p hp
  let _ : IsProbabilityMeasure (orderedPoissonWorldlineRaw r p) :=
    inferInstanceAs (IsProbabilityMeasure ((orderedFairWorldlineSigns V).prod (markedPoissonCircleLaw r p)))
  exact orderedWorldlineUnweightedMeshRegistration_of_poissonCycle _ _ s d g hg
    (orderedPoisson_cycleRegistration_of_rawCylinders (orderedPoissonWorldlineRaw r p)
      orderedPoissonWorldlineCloses orderedPoissonWorldlineCloses_measurable _ g
      orderedPoissonWorldlineRead_measurable
      (fun M a => orderedPoissonWorldlineRaw_closed_cylinder M r p hp g hr a))

end TFIMCKG
