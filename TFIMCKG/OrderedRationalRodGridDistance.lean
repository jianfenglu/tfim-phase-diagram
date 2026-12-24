module
public import TFIMCKG.OrderedLocalPhysicalGridApproximants
public import TFIMCKG.OrderedSingletonAmbientMarginal
public import TFIMCKG.OrderedSingletonPoissonMoment

/-! Finite-grid L¹ discrepancy is a bounded rational-coordinate
observable. On supported finite-jump paths its one-sided limit is
exactly the discrepancy to the physical path. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical NNReal Topology Interval BigOperators

abbrev OrderedSingleRationalRod := OrderedWorldlineRationalTime→Bool

def orderedSingleRodGrid (M : ℕ) (X : OrderedSingleRationalRod) (t : ℝ) : Bool :=
  X (orderedRationalMeshTime M (halfOpenCircleCell M t))

def orderedRodGridGap (M L : ℕ) (X : OrderedSingleRationalRod) : ℝ :=
  ∫ t,|spin (orderedSingleRodGrid M X t)-spin (orderedSingleRodGrid L X t)| ∂halfOpenCircleVolume

theorem orderedSingleRodGrid_measurable (M : ℕ) (X : OrderedSingleRationalRod) :
    Measurable (orderedSingleRodGrid M X) :=
  (measurable_of_countable (fun i : Fin (M+1)=>X (orderedRationalMeshTime M i))).comp
    (halfOpenCircleCell_measurable M)

theorem orderedRodGridGap_finite (M L : ℕ) :
    OrderedFiniteRationalObservable (orderedRodGridGap M L) :=
  orderedFiniteRationalObservable_of_queries
    (Sum.elim (orderedRationalMeshTime M) (orderedRationalMeshTime L))
    (fun z=>∫ t,|spin (z (.inl (halfOpenCircleCell M t)))-
      spin (z (.inr (halfOpenCircleCell L t)))| ∂halfOpenCircleVolume)

theorem orderedSpinGap_integrable (p q : ℝ→Bool) (hp : Measurable p) (hq : Measurable q) :
    Integrable (fun t=>|spin (p t)-spin (q t)|) halfOpenCircleVolume := by
  apply (integrable_const (2:ℝ)).mono'
  · exact (continuous_abs.measurable.comp (((measurable_of_countable spin).comp hp).sub
      ((measurable_of_countable spin).comp hq))).aestronglyMeasurable
  · exact ae_of_all _ (fun t=>by
      rw [Real.norm_eq_abs,abs_abs]
      cases p t <;> cases q t <;> norm_num [spin])

theorem orderedRodGridGap_nonneg (M L : ℕ) (X : OrderedSingleRationalRod) :
    0≤orderedRodGridGap M L X :=
  integral_nonneg (fun _=>abs_nonneg _)

theorem orderedRodGridGap_le_two (M L : ℕ) (X : OrderedSingleRationalRod) :
    orderedRodGridGap M L X≤2 := by
  unfold orderedRodGridGap
  have hI := orderedSpinGap_integrable _ _
    (orderedSingleRodGrid_measurable M X) (orderedSingleRodGrid_measurable L X)
  simpa using integral_mono hI (integrable_const (2:ℝ)) (fun t=>by
    cases orderedSingleRodGrid M X t <;> cases orderedSingleRodGrid L X t <;> norm_num [spin])

theorem orderedSingleRodGrid_read (M : ℕ) (p : ℝ→Bool) :
    orderedSingleRodGrid M (fun t=>p (t.val:ℝ))=orderedWorldlineGridHold M p := by
  funext t
  simp only [orderedSingleRodGrid,orderedRationalMeshTime_real,orderedWorldlineGridHold]

theorem orderedPhysicalRod_twoGrid_error (M L : ℕ) (p : ℝ→Bool) (S : Finset ℝ)
    (hm : Measurable p) (hs : orderedWorldlineHasFiniteCuts S p) :
    orderedRodGridGap M L (fun t=>p (t.val:ℝ)) ≤
      2*(S.card:ℝ)*(1/((M:ℝ)+1)+1/((L:ℝ)+1)) := by
  unfold orderedRodGridGap
  simp_rw [orderedSingleRodGrid_read]
  let f := orderedWorldlineGridHold M p
  let h := orderedWorldlineGridHold L p
  have hf := orderedWorldline_gridHold_measurable M p
  have hh := orderedWorldline_gridHold_measurable L p
  have h1 := orderedSpinGap_integrable f p hf hm
  have h2 := orderedSpinGap_integrable h p hh hm
  calc
    _ ≤ ∫ t,|spin (f t)-spin (p t)|+|spin (h t)-spin (p t)| ∂halfOpenCircleVolume := by
      apply integral_mono (orderedSpinGap_integrable f h hf hh) (h1.add h2)
      intro t
      change |spin (f t)-spin (h t)|≤|spin (f t)-spin (p t)|+|spin (h t)-spin (p t)|
      simpa only [abs_sub_comm (spin (p t)) (spin (h t))] using
        abs_sub_le (spin (f t)) (spin (p t)) (spin (h t))
    _ = (∫ t,|spin (f t)-spin (p t)| ∂halfOpenCircleVolume)+
        (∫ t,|spin (h t)-spin (p t)| ∂halfOpenCircleVolume) :=
      integral_add h1 h2
    _ ≤ 2*(S.card:ℝ)/((M:ℝ)+1)+2*(S.card:ℝ)/((L:ℝ)+1) := add_le_add
      (orderedWorldline_gridHold_spinError M S p hm hs) (orderedWorldline_gridHold_spinError L S p hm hs)
    _ = _ := by ring

theorem orderedMeshLeftPoint_tendsto (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun M => orderedWorldlineStepTime M (halfOpenCircleCell M t)) atTop (𝓝 t) := by
  have h (M : ℕ) := (orderedRiemannCell_eq_interval_for_error M t ht (halfOpenCircleCell M t)).mp rfl
  have hlow (M : ℕ) : t - 1/((M:ℝ)+1) ≤ orderedWorldlineStepTime M (halfOpenCircleCell M t) := by
    have h₁ := (h M).2
    change t < ((halfOpenCircleCell M t).val+1:ℝ)/((M:ℝ)+1) at h₁
    rw [add_div] at h₁
    unfold orderedWorldlineStepTime
    linarith only [h₁]
  have hhigh (M : ℕ) : orderedWorldlineStepTime M (halfOpenCircleCell M t) ≤ t := (h M).1
  have hT : Tendsto (fun M : ℕ=>t-1/((M:ℝ)+1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x:=t)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hT tendsto_const_nhds hlow hhigh

theorem orderedRodGridGap_tendsto (M : ℕ) (p : ℝ→Bool)
    (hp : OrderedFiniteJump (fun t=>spin (p t))) :
    Tendsto (fun L=>orderedRodGridGap M L (fun q=>p (q.val:ℝ))) atTop
      (𝓝 (∫ t,|spin (orderedWorldlineGridHold M p t)-spin (p t)| ∂halfOpenCircleVolume)) := by
  let Q (L : ℕ) := fun t=>|spin (orderedWorldlineGridHold M p t)-spin (orderedWorldlineGridHold L p t)|
  have hQ (L : ℕ) : AEStronglyMeasurable (Q L) halfOpenCircleVolume :=
    (orderedSpinGap_integrable _ _ (orderedWorldline_gridHold_measurable M p)
      (orderedWorldline_gridHold_measurable L p)).aestronglyMeasurable
  have hB (L : ℕ) : ∀ᵐ t ∂halfOpenCircleVolume,‖Q L t‖≤2 :=
    ae_of_all _ (fun t=>by
      change ‖|spin (orderedWorldlineGridHold M p t)-spin (orderedWorldlineGridHold L p t)|‖≤2
      rw [Real.norm_eq_abs,abs_abs]
      cases orderedWorldlineGridHold M p t <;> cases orderedWorldlineGridHold L p t <;> norm_num [spin])
  obtain ⟨S,hS⟩ := hp
  have hnull : halfOpenCircleVolume (S : Set ℝ)=0 := by
    have he : volume (S : Set ℝ)=0 := S.finite_toSet.countable.measure_zero volume
    exact le_antisymm ((Measure.restrict_le_self _).trans_eq he) bot_le
  have hgood : ∀ᵐ t ∂halfOpenCircleVolume,t∉S := ae_iff.mpr (by simpa using hnull)
  have hsupp : ∀ᵐ t ∂halfOpenCircleVolume,t∈Set.Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
  have hLim : ∀ᵐ t ∂halfOpenCircleVolume,
      Tendsto (fun L=>Q L t) atTop
        (𝓝 |spin (orderedWorldlineGridHold M p t)-spin (p t)|) := by
    filter_upwards [hgood,hsupp] with t ht hts
    have hLoc := (orderedMeshLeftPoint_tendsto t hts).eventually (hS t ht)
    have hEq : (fun L=>Q L t) =ᶠ[atTop] fun _=>|spin (orderedWorldlineGridHold M p t)-spin (p t)| := by
      filter_upwards [hLoc] with L hL
      unfold Q
      exact congrArg (fun q : ℝ=>|spin (orderedWorldlineGridHold M p t)-q|) hL
    exact tendsto_const_nhds.congr' hEq.symm
  have h := tendsto_integral_filter_of_dominated_convergence (fun _=>2)
    (Eventually.of_forall hQ) (Eventually.of_forall hB) (integrable_const 2) hLim
  simpa only [orderedRodGridGap,orderedSingleRodGrid_read,Q] using h

def orderedRodGridDefect (M : ℕ) (X : OrderedSingleRationalRod) : ℝ :=
  max 0 (min 2 (Filter.limsup (fun L=>orderedRodGridGap M L X) atTop))

theorem orderedRodGridDefect_measurable (M : ℕ) : Measurable (orderedRodGridDefect M) := by
  exact measurable_const.max (measurable_const.min (Measurable.limsup
    (fun L=>orderedFiniteRationalObservable_measurable (orderedRodGridGap_finite M L))))

theorem orderedRodGridDefect_bounds (M : ℕ) (X : OrderedSingleRationalRod) :
    0≤orderedRodGridDefect M X ∧ orderedRodGridDefect M X≤2 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem orderedRodGridDefect_read (M : ℕ) (p : ℝ→Bool)
    (hp : OrderedFiniteJump (fun t=>spin (p t))) :
    orderedRodGridDefect M (fun q=>p (q.val:ℝ)) =
      ∫ t,|spin (orderedWorldlineGridHold M p t)-spin (p t)| ∂halfOpenCircleVolume := by
  have ht := orderedRodGridGap_tendsto M p hp
  have hLo := ge_of_tendsto ht (Eventually.of_forall (fun L=>orderedRodGridGap_nonneg M L _))
  have hHi := le_of_tendsto ht (Eventually.of_forall (fun L=>orderedRodGridGap_le_two M L _))
  unfold orderedRodGridDefect
  rw [ht.limsup_eq,min_eq_right hHi,max_eq_right hLo]

end TFIMCKG
