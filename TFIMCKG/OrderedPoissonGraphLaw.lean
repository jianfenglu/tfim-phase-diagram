module

public import TFIMCKG.OrderedPoissonGraphPaths
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The exact finite FK Poisson-grid counterpart realized by the common
point process, with the same normalized fugacity as the physical mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators NNReal ENNReal Topology

variable {V E : Type*} [Fintype V] [Fintype E]
variable [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)]

private def graphCellEquiv (M : ℕ) : ((E ⊕ V) × Fin (M+1)) ≃ GraphFKEdge V E M where
  toFun z := match z.1 with | .inl e => .inl (e,z.2) | .inr x => .inr (x,z.2)
  invFun e := match e with | .inl (e,t) => (.inl e,t) | .inr (x,t) => (.inr x,t)
  left_inv z := by rcases z with ⟨e|x,t⟩ <;> rfl
  right_inv z := by rcases z with ⟨e,t⟩|⟨x,t⟩ <;> rfl

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
private theorem graphPoissonSampleOpen_cell {n M : ℕ} (z : Fin n → (E ⊕ V) × ℝ)
    (c : (E ⊕ V) × Fin (M+1)) :
    graphPoissonSampleOpen z M (graphCellEquiv M c) =
      markedCellOpen (graphPoissonCellIsDeath M (graphCellEquiv M c))
        (markAllocationCounts n (markedPoissonCircleCell M ∘ z) c) := by
  rcases c with ⟨e|x,t⟩
  · simp only [graphCellEquiv,Equiv.coe_fn_mk,graphPoissonSampleOpen,graphPoissonCellIsDeath,
      markedOpen,markedCellOpen,circleSampleGridBits]
    congr 1
    simp [Nat.pos_iff_ne_zero]
  · simp only [graphCellEquiv,Equiv.coe_fn_mk,graphPoissonSampleOpen,graphPoissonCellIsDeath,
      markedOpen,markedCellOpen,ite_true,circleSampleGridBits]
    simp [Nat.pos_iff_ne_zero]

/-- Probability of every actual thresholded configuration on the common
point process. The hypotheses simply assign the physical intensities
to their spatial/temporal mark types. -/
theorem graphPoissonSampleOpen_real_mass (M : ℕ) (J : E → ℝ)
    (g : ℝ) (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1)
    (hS : ∀ e : E, (r:ℝ)*(p (.inl e):ℝ) = 2*J e)
    (hT : ∀ x : V, (r:ℝ)*(p (.inr x):ℝ) = g)
    (a : GraphFKEdge V E M → Bool) :
    (markedPoissonCircleLaw r p).real {z : PoissonIIDMarks ((E ⊕ V) × ℝ) |
        graphPoissonSampleOpen z.2 M = a} =
      bernoulliProductMass (graphMeshPoissonOpen M J g) a := by
  classical
  let Q := graphCellEquiv (V := V) (E := E) M
  let T := (E ⊕ V) × Fin (M+1)
  let f := fun z : PoissonIIDMarks ((E ⊕ V) × ℝ) =>
    markAllocationCounts z.1 (markedPoissonCircleCell M ∘ z.2)
  let d := fun c : T => graphPoissonCellIsDeath M (Q c)
  let r' := fun c : T => r * p c.1 / ((M:ℝ≥0)+1)
  let H := fun c : T => {n : ℕ | markedCellOpen (d c) n = a (Q c)}
  have hmeas : MeasurableSet (Set.pi (Set.univ : Set T) H) :=
    MeasurableSet.univ_pi (fun _ => Set.Countable.measurableSet (Set.to_countable _))
  have hmap := markedPoissonCircle_counts_hasLaw r p hp M
  have hset : {z : PoissonIIDMarks ((E ⊕ V) × ℝ) | graphPoissonSampleOpen z.2 M = a} =
      f ⁻¹' (Set.pi (Set.univ : Set T) H) := by
    ext z
    constructor
    · intro hz
      change graphPoissonSampleOpen z.2 M = a at hz
      simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,H,Set.mem_ofPred_eq]
      intro c
      have hh := graphPoissonSampleOpen_cell z.2 c
      change graphPoissonSampleOpen z.2 M (Q c) = markedCellOpen (d c) (f z c) at hh
      simpa [hz] using hh.symm
    · intro hz
      change graphPoissonSampleOpen z.2 M = a
      funext e
      obtain ⟨c,rfl⟩ := Q.surjective e
      have hh := graphPoissonSampleOpen_cell z.2 c
      change graphPoissonSampleOpen z.2 M (Q c) = markedCellOpen (d c) (f z c) at hh
      exact hh.trans (hz c (Set.mem_univ c))
  rw [hset,measureReal_def, ← Measure.map_apply_of_aemeasurable hmap.aemeasurable hmeas,
    hmap.map_eq, Measure.pi_pi,ENNReal.toReal_prod]
  unfold bernoulliProductMass
  apply Fintype.prod_equiv Q
  intro c
  change (poissonMeasure (r' c)).real (H c) =
    bernoulliBitMass (graphMeshPoissonOpen M J g (Q c)) (a (Q c))
  rw [poissonMeasure_markedCellOpen (d c) (a (Q c)) (r' c)]
  congr 1
  rcases c with ⟨e|x,t⟩
  · simp [d,Q,graphCellEquiv,markedCellOpenProbability,graphPoissonCellIsDeath,graphMeshPoissonOpen,r',hS]
  · simp [d,Q,graphCellEquiv,markedCellOpenProbability,graphPoissonCellIsDeath,graphMeshPoissonOpen,r',hT]

omit [MeasurableSingletonClass (E ⊕ V)] in
/-- The common marked sample's total number of events has the exact
Poisson law whose exponential moments control all finite graph meshes. -/
theorem markedPoissonCircle_total_hasLaw (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1) :
    HasLaw (fun w : PoissonIIDMarks ((E ⊕ V) × ℝ) => w.1) (poissonMeasure r)
       (markedPoissonCircleLaw r p) := by
  let _ : IsProbabilityMeasure (poissonTagLaw p) := ⟨by
    rw [poissonTagLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp_rw [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
    exact_mod_cast hp⟩
  exact poissonIID_total_hasLaw r ((poissonTagLaw p).prod halfOpenCircleVolume)

omit [MeasurableSingletonClass (E ⊕ V)] in
theorem markedPoissonCircle_isProbabilityMeasure (r : ℝ≥0) (p : E ⊕ V → ℝ≥0)
    (hp : ∑ i, p i = 1) : IsProbabilityMeasure (markedPoissonCircleLaw r p) := by
  have h := (markedPoissonCircle_total_hasLaw r p hp).map_eq
  exact ⟨by
    have hh := congrArg (fun m : Measure ℕ => m Set.univ) h
    simpa [Measure.map_apply measurable_poissonIIDTotal (by simp : MeasurableSet (Set.univ : Set ℕ))]
      using hh⟩

private theorem graphSampleOpen_measurable_with (M : ℕ)
    [m : MeasurableSpace (GraphFKEdge V E M → Bool)] :
    Measurable (fun z : PoissonIIDMarks ((E ⊕ V) × ℝ) => graphPoissonSampleOpen z.2 M) := by
  let Q := graphCellEquiv (V := V) (E := E) M
  let T := (E ⊕ V) × Fin (M+1)
  let G := fun (a : T → ℕ) (e : GraphFKEdge V E M) =>
    markedCellOpen (graphPoissonCellIsDeath M e) (a (Q.symm e))
  have hmeas (n : ℕ) : Measurable (fun z : Fin n → (E ⊕ V) × ℝ =>
      markAllocationCounts n (markedPoissonCircleCell M ∘ z)) :=
    (measurable_of_countable (markAllocationCounts n)).comp
      (Measurable.of_eval fun i => (markedPoissonCircleCell_measurable M).comp (measurable_pi_apply i))
  apply (measurable_markList_iff _).mpr
  intro n
  convert (measurable_of_countable G).comp (hmeas n) using 1
  funext z e
  dsimp [G]
  have h := graphPoissonSampleOpen_cell z (Q.symm e)
  change graphPoissonSampleOpen z M (Q (Q.symm e)) = _ at h
  simpa [Q] using h

/-- Integrating an arbitrary observable of the actual Poisson mesh
bits against the common Poisson law is exactly the independent
Bernoulli expectation with the physical cell rates. -/
theorem graphPoissonSampleOpen_integral (M : ℕ) (J : E → ℝ) (g : ℝ) (r : ℝ≥0)
    (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1)
    (hS : ∀ e : E, (r:ℝ)*(p (.inl e):ℝ) = 2*J e)
    (hT : ∀ x : V, (r:ℝ)*(p (.inr x):ℝ) = g)
    (f : (GraphFKEdge V E M → Bool) → ℝ) :
    (∫ z, f (graphPoissonSampleOpen z.2 M) ∂markedPoissonCircleLaw r p) =
      ∑ a, bernoulliProductMass (graphMeshPoissonOpen M J g) a * f a := by
  let A := GraphFKEdge V E M → Bool
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let μ := markedPoissonCircleLaw r p
  let _ : IsProbabilityMeasure μ := markedPoissonCircle_isProbabilityMeasure r p hp
  let T := fun z : PoissonIIDMarks ((E ⊕ V) × ℝ) => graphPoissonSampleOpen z.2 M
  have hTmeas : Measurable T := graphSampleOpen_measurable_with M
  let _ : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hTmeas.aemeasurable).mpr inferInstance
  let F : A → ℝ := f
  change ∫ z, F (T z) ∂μ = _
  rw [← integral_map hTmeas.aemeasurable ((measurable_of_countable F).aestronglyMeasurable),
      integral_fintype Integrable.of_finite]
  apply Finset.sum_congr (by ext; simp)
  intro a _
  have he : T ⁻¹' ({a} : Set A) = {z | graphPoissonSampleOpen z.2 M = a} := by
    ext z
    simp [T]
  simp only [measureReal_def,Measure.map_apply hTmeas (measurableSet_singleton a),he,smul_eq_mul,F,μ]
  rw [← measureReal_def,graphPoissonSampleOpen_real_mass M J g r p hp hS hT a]

/-- The actual common finite Poisson grid realizes the normalized
cluster-reweighted expectation, not only the underlying configuration
law. In particular its normalizing denominator is retained exactly. -/
theorem graphPoissonSampleOpen_reweightedMean (M : ℕ) (src dst : E → V)
    (J : E → ℝ) (g : ℝ) (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1)
    (hS : ∀ e : E, (r:ℝ)*(p (.inl e):ℝ) = 2*J e)
    (hT : ∀ x : V, (r:ℝ)*(p (.inr x):ℝ) = g)
    (f : (GraphFKEdge V E M → Bool) → ℝ) :
    commonPoissonFKMean (markedPoissonCircleLaw r p)
      (fun z => graphMeshClusters M src dst (graphPoissonSampleOpen z.2 M))
      (fun z => f (graphPoissonSampleOpen z.2 M)) =
      graphMeshReweightedMean M src dst (graphMeshPoissonOpen M J g) f := by
  unfold commonPoissonFKMean graphMeshReweightedMean
  rw [graphPoissonSampleOpen_integral M J g r p hp hS hT
        (fun a => (2:ℝ)^graphMeshClusters M src dst a * f a),
      graphPoissonSampleOpen_integral M J g r p hp hS hT
        (fun a => (2:ℝ)^graphMeshClusters M src dst a)]

omit [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
/-- Each death closes at most one edge, even before ruling out
collisions. The total Poisson count thus dominates every mesh. -/
theorem graphPoissonSample_cluster_bound (M : ℕ) (src dst : E → V)
    {n : ℕ} (z : Fin n → (E ⊕ V) × ℝ) :
    graphMeshClusters M src dst (graphPoissonSampleOpen z M) ≤ Fintype.card V+n := by
  classical
  let f := markAllocationCounts n (markedPoissonCircleCell M ∘ z)
  refine (graphMeshClusters_le_columns_add_deaths M src dst _).trans (Nat.add_le_add_left ?_ _)
  have h (e : GraphFKVertex V M) : graphPoissonSampleOpen z M (.inr e) = false →
      1 ≤ f (.inr e.1,e.2) := by
    have hh := graphPoissonSampleOpen_cell z (.inr e.1,e.2)
    rcases e with ⟨x,t⟩
    change graphPoissonSampleOpen z M (.inr (x,t)) =
      markedCellOpen true (f (.inr x,t)) at hh
    rw [hh]
    intro he
    have hne : f (.inr x,t) ≠ 0 := by
      intro hz
      simp [markedCellOpen,hz] at he
    exact Nat.one_le_iff_ne_zero.mpr hne
  unfold graphMeshDeathCount
  calc
    _ = ∑ _z ∈ Finset.univ.filter (fun x : GraphFKVertex V M =>
        graphPoissonSampleOpen z M (.inr x) = false), (1:ℕ) := by simp
    _ ≤ ∑ e ∈ Finset.univ.filter (fun x : GraphFKVertex V M =>
        graphPoissonSampleOpen z M (.inr x) = false), f (.inr e.1,e.2) := by
      apply Finset.sum_le_sum
      intro e he
      exact h e (Finset.mem_filter.mp he).2
    _ ≤ ∑ e : GraphFKVertex V M, f (.inr e.1,e.2) := by
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ c : (E ⊕ V) × Fin (M+1), f c := by
      simp only [Fintype.sum_prod_type,Fintype.sum_sum_type]
      exact Nat.le_add_left _ _
    _ = n := markAllocation_sum n _

end TFIMCKG
