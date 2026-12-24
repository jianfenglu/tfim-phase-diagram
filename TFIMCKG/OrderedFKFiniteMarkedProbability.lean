module
public import TFIMCKG.OrderedFKStableObservableLimit

/-! Literal finite normalized continuum FK probability measure on
tagged Poisson bridge/death marks, not merely a spin marginal or
the numerical ratio defining one connection event. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators NNReal ENNReal Topology

def orderedFK_stabilizedCount {Ω : Type*} (f : ℕ → Ω → ℕ) (w : Ω) : ℕ :=
  if h : ∃ v, ∀ᶠ m in atTop, f m w = v then h.choose else 0

private theorem orderedFK_stabilizedCount_eq {Ω : Type*} (f : ℕ → Ω → ℕ) (w : Ω) (v : ℕ)
    (h : ∀ᶠ m in atTop, f m w = v) : orderedFK_stabilizedCount f w = v := by
  have he : ∃ u, ∀ᶠ m in atTop, f m w = u := ⟨v,h⟩
  unfold orderedFK_stabilizedCount
  rw [dite_eq_left he]
  obtain ⟨m,a,b⟩ := (he.choose_spec.and h).exists
  exact a.symm.trans b

private theorem orderedFK_measurable_stabilizedCount {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℕ) (hf : ∀ m, Measurable (f m)) : Measurable (orderedFK_stabilizedCount f) := by
  let B := fun v : ℕ => {w | ∀ᶠ m in atTop, f m w = v}
  have hB (v : ℕ) : MeasurableSet (B v) := by
    have hset : B v = ⋃ k : ℕ, ⋂ m : ℕ, ⋂ _ : m ≥ k, (f m) ⁻¹' {v} := by
      ext w
      simp [B,Filter.eventually_atTop]
    rw [hset]
    exact MeasurableSet.iUnion (fun k => MeasurableSet.iInter (fun m =>
      MeasurableSet.iInter (fun _ : m ≥ k => hf m (measurableSet_singleton v))))
  have hpre (v : ℕ) : MeasurableSet (orderedFK_stabilizedCount f ⁻¹' {v}) := by
    let D := (⋃ j : ℕ, B j)ᶜ
    have hD : MeasurableSet D := (MeasurableSet.iUnion hB).compl
    have he : orderedFK_stabilizedCount f ⁻¹' {v} = B v ∪ (if v = 0 then D else ∅) := by
      ext w
      by_cases h : ∃ j, ∀ᶠ m in atTop, f m w = j
      · obtain ⟨j,hj⟩ := h
        have hnd : w ∉ D := by simpa [D,B] using (show ∃ j, ∀ᶠ m in atTop, f m w = j from ⟨j,hj⟩)
        have hmem : w ∈ B v ↔ j = v := by
          constructor
          · intro hh
            obtain ⟨m,a,b⟩ := (hj.and hh).exists
            exact a.symm.trans b
          · rintro rfl
            exact hj
        simp [orderedFK_stabilizedCount_eq f w j hj,hmem,hnd]
      · have hd : w ∈ D := by simpa [D,B] using h
        have hb : w ∉ B v := fun hv => h ⟨v,hv⟩
        simp only [Set.mem_preimage,Set.mem_singleton_iff]
        rw [show orderedFK_stabilizedCount f w = 0 by unfold orderedFK_stabilizedCount; rw [dite_eq_right h]]
        simp [hb,hd,eq_comm]
    rw [he]
    exact (hB v).union (by split <;> simp [hD])
  intro s _
  rw [show orderedFK_stabilizedCount f ⁻¹' s = ⋃ j : s, orderedFK_stabilizedCount f ⁻¹' {j.1} by
    ext w
    simp]
  exact MeasurableSet.iUnion (fun j => hpre j.1)


variable {V E : Type*} [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)]
variable [MeasurableSingletonClass (E ⊕ V)]

theorem orderedFK_markedMeshObservable_measurable (M : ℕ) {A : Type*} [MeasurableSpace A]
    (f : (GraphFKEdge V E M → Bool) → A) :
    Measurable (fun w : PoissonIIDMarks ((E ⊕ V) × ℝ) => f (graphPoissonSampleOpen w.2 M)) := by
  let T := (E ⊕ V) × Fin (M+1)
  let f' (a : T → ℕ) := f (markedOpen
      (fun e : E × Fin (M+1) => decide (0 < a (.inl e.1,e.2)))
      (fun e : V × Fin (M+1) => decide (0 < a (.inr e.1,e.2))))
  apply (measurable_markList_iff _).mpr
  intro n
  have hmeas : Measurable (fun z : Fin n → (E ⊕ V) × ℝ =>
      markAllocationCounts n (markedPoissonCircleCell M ∘ z)) :=
    (measurable_of_countable (markAllocationCounts n)).comp
      (Measurable.of_eval fun i => (markedPoissonCircleCell_measurable M).comp (measurable_pi_apply i))
  exact (measurable_of_countable f').comp hmeas

def orderedFKMeasurableClusterCount (s d : E→V) (w : PoissonIIDMarks ((E⊕V)×ℝ)) : ℕ :=
  orderedFK_stabilizedCount (fun M z=>graphMeshClusters M s d (graphPoissonSampleOpen z.2 M)) w

theorem orderedFKMeasurableClusterCount_measurable (s d : E→V) :
    Measurable (orderedFKMeasurableClusterCount s d) :=
  orderedFK_measurable_stabilizedCount _ (fun M=>
    orderedFK_markedMeshObservable_measurable M (graphMeshClusters M s d))

theorem orderedFKMeasurableClusterCount_eq_circle_ae (s d : E→V)
    (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ x,p x=1)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1) :
    orderedFKMeasurableClusterCount s d =ᵐ[markedPoissonCircleLaw r p]
      circleGraphMarkedClusters s d Q := by
  filter_upwards [graphPoissonSample_observations_eventually s d r p hp Q hQ] with w hw
  exact orderedFK_stabilizedCount_eq _ _ _ (hw.mono (fun _ h=>h.1))

theorem orderedFKMeasurableClusterCount_bound (s d : E→V)
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) :
    orderedFKMeasurableClusterCount s d w≤Fintype.card V+w.1 := by
  unfold orderedFKMeasurableClusterCount orderedFK_stabilizedCount
  split
  · rename_i h
    obtain ⟨M,hM⟩ := h.choose_spec.exists
    exact hM ▸ graphPoissonSample_cluster_bound M s d w.2
  · exact Nat.zero_le _

def orderedFKCircleMarkWeight (s d : E→V) (w : PoissonIIDMarks ((E⊕V)×ℝ)) : ℝ :=
  (2:ℝ)^(orderedFKMeasurableClusterCount s d w)

theorem orderedFKCircleMarkWeight_measurable (s d : E→V) :
    Measurable (orderedFKCircleMarkWeight s d) :=
  (measurable_of_countable (fun n : ℕ=>(2:ℝ)^n)).comp
    (orderedFKMeasurableClusterCount_measurable s d)

theorem orderedFKCircleMarkWeight_integrable (s d : E→V)
    (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ x,p x=1) :
    Integrable (orderedFKCircleMarkWeight s d) (markedPoissonCircleLaw r p) := by
  let N := fun w : PoissonIIDMarks ((E⊕V)×ℝ)=>w.1
  have hN := markedPoissonCircle_total_hasLaw r p hp
  have hI : Integrable (fun w : PoissonIIDMarks ((E⊕V)×ℝ)=>(2:ℝ)^Fintype.card V*(2:ℝ)^(N w))
      (markedPoissonCircleLaw r p) :=
    (hN.integrable_comp (poissonMeasure_powMoment r 2 (by norm_num)).1).const_mul _
  apply hI.mono' (orderedFKCircleMarkWeight_measurable s d).aestronglyMeasurable
  exact ae_of_all _ (fun w=>by
    rw [Real.norm_of_nonneg (by unfold orderedFKCircleMarkWeight; positivity),←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (orderedFKMeasurableClusterCount_bound s d w))

theorem orderedFKCircleMarkWeight_integral_pos (s d : E→V)
    (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ x,p x=1) :
    0<∫w,orderedFKCircleMarkWeight s d w ∂markedPoissonCircleLaw r p := by
  let _ : IsProbabilityMeasure (markedPoissonCircleLaw r p) := markedPoissonCircle_isProbabilityMeasure r p hp
  have hn (w : PoissonIIDMarks ((E⊕V)×ℝ)) : (1:ℝ)≤orderedFKCircleMarkWeight s d w :=
    one_le_pow₀ (by norm_num)
  have h := integral_mono (integrable_const (1:ℝ)) (orderedFKCircleMarkWeight_integrable s d r p hp) hn
  exact (show (0:ℝ)<1 by norm_num).trans_le (by simpa using h)

def orderedNormalizedFKCircleMarks (s d : E→V) (r : ℝ≥0) (p : E⊕V→ℝ≥0) :
    Measure (PoissonIIDMarks ((E⊕V)×ℝ)) :=
  let ν := markedPoissonCircleLaw r p
  let W := orderedFKCircleMarkWeight s d
  ν.withDensity (fun w=>ENNReal.ofReal (W w/(∫z,W z ∂ν)))

theorem orderedNormalizedFKCircleMarks_integral (s d : E→V)
    (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ x,p x=1)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (F : PoissonIIDMarks ((E⊕V)×ℝ)→ℝ) :
    (∫w,F w ∂orderedNormalizedFKCircleMarks s d r p)=
      commonPoissonFKMean (markedPoissonCircleLaw r p) (circleGraphMarkedClusters s d Q) F := by
  let ν := markedPoissonCircleLaw r p
  let W := orderedFKCircleMarkWeight s d
  let z := ∫w,W w ∂ν
  have hz : 0<z := orderedFKCircleMarkWeight_integral_pos s d r p hp
  have hm : Measurable W := orderedFKCircleMarkWeight_measurable s d
  change (∫w,F w ∂ν.withDensity (fun w=>ENNReal.ofReal (W w/z)))=_
  rw [integral_withDensity_eq_integral_toReal_smul ((hm.div_const z).ennreal_ofReal)
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  have he : (∫w,(ENNReal.ofReal (W w/z)).toReal • F w ∂ν)=z⁻¹*(∫w,W w*F w ∂ν) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun w=>by
      change (ENNReal.ofReal (W w/z)).toReal • F w=z⁻¹*(W w*F w)
      have hw : 0≤W w := by unfold W orderedFKCircleMarkWeight; positivity
      rw [ENNReal.toReal_ofReal (div_nonneg hw hz.le),smul_eq_mul,div_eq_mul_inv]
      ring)
  rw [he]
  have hK := orderedFKMeasurableClusterCount_eq_circle_ae s d r p hp Q hQ
  have hW : W=ᵐ[ν] fun w=>(2:ℝ)^(circleGraphMarkedClusters s d Q w) := by
    filter_upwards [hK] with w h
    exact congrArg (fun n : ℕ=>(2:ℝ)^n) h
  have hpF : (∫w,W w*F w ∂ν)=(∫w,(2:ℝ)^(circleGraphMarkedClusters s d Q w)*F w ∂ν) := by
    apply integral_congr_ae
    filter_upwards [hW] with w h
    rw [h]
  unfold commonPoissonFKMean
  rw [hpF,←integral_congr_ae hW]
  change z⁻¹*(∫w,(2:ℝ)^(circleGraphMarkedClusters s d Q w)*F w ∂ν) =
    (∫w,(2:ℝ)^(circleGraphMarkedClusters s d Q w)*F w ∂ν)/z
  ring

theorem orderedNormalizedFKCircleMarks_isProbability (s d : E→V)
    (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ x,p x=1) :
    IsProbabilityMeasure (orderedNormalizedFKCircleMarks s d r p) := by
  apply (isProbabilityMeasure_iff_real).2
  have hz : (∫w,orderedFKCircleMarkWeight s d w ∂markedPoissonCircleLaw r p)≠0 :=
    (orderedFKCircleMarkWeight_integral_pos s d r p hp).ne'
  have hW : orderedFKCircleMarkWeight s d =ᵐ[markedPoissonCircleLaw r p]
      fun w=>(2:ℝ)^(circleGraphMarkedClusters s d ∅ w) := by
    filter_upwards [orderedFKMeasurableClusterCount_eq_circle_ae s d r p hp ∅ (by simp)] with w h
    exact congrArg (fun n : ℕ=>(2:ℝ)^n) h
  have h := orderedNormalizedFKCircleMarks_integral s d r p hp ∅ (by simp) (fun _=>1)
  rw [integral_const,smul_eq_mul,mul_one,commonPoissonFKMean] at h
  simp only [mul_one] at h
  rw [←integral_congr_ae hW,div_self hz] at h
  exact h

end TFIMCKG
