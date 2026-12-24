module
public import TFIMCKG.OrderedPoissonGraphLimit

/-! Normalize both laws with their actual cluster fugacity while
passing any bounded observable that stabilizes on the common process.
The observable can be a whole path event, not just finitely many
specified endpoint queries. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators NNReal Topology

private def stabilizedNat {Ω : Type*} (f : ℕ → Ω → ℕ) (w : Ω) : ℕ :=
  if h : ∃ v, ∀ᶠ m in atTop, f m w = v then h.choose else 0

private theorem stabilizedNat_eq {Ω : Type*} (f : ℕ → Ω → ℕ) (w : Ω) (v : ℕ)
    (h : ∀ᶠ m in atTop, f m w = v) : stabilizedNat f w = v := by
  have he : ∃ u, ∀ᶠ m in atTop, f m w = u := ⟨v,h⟩
  unfold stabilizedNat
  rw [dite_eq_left he]
  obtain ⟨m,a,b⟩ := (he.choose_spec.and h).exists
  exact a.symm.trans b

private theorem measurable_stabilizedNat {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℕ) (hf : ∀ m, Measurable (f m)) : Measurable (stabilizedNat f) := by
  let B := fun v : ℕ => {w | ∀ᶠ m in atTop, f m w = v}
  have hB (v : ℕ) : MeasurableSet (B v) := by
    have hset : B v = ⋃ k : ℕ, ⋂ m : ℕ, ⋂ _ : m ≥ k, (f m) ⁻¹' {v} := by
      ext w
      simp [B,Filter.eventually_atTop]
    rw [hset]
    exact MeasurableSet.iUnion (fun k => MeasurableSet.iInter (fun m =>
      MeasurableSet.iInter (fun _ : m ≥ k => hf m (measurableSet_singleton v))))
  have hpre (v : ℕ) : MeasurableSet (stabilizedNat f ⁻¹' {v}) := by
    let D := (⋃ j : ℕ, B j)ᶜ
    have hD : MeasurableSet D := (MeasurableSet.iUnion hB).compl
    have he : stabilizedNat f ⁻¹' {v} = B v ∪ (if v = 0 then D else ∅) := by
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
        simp [stabilizedNat_eq f w j hj,hmem,hnd]
      · have hd : w ∈ D := by simpa [D,B] using h
        have hb : w ∉ B v := fun hv => h ⟨v,hv⟩
        simp only [Set.mem_preimage,Set.mem_singleton_iff]
        rw [show stabilizedNat f w = 0 by unfold stabilizedNat; rw [dite_eq_right h]]
        simp [hb,hd,eq_comm]
    rw [he]
    exact (hB v).union (by split <;> simp [hD])
  intro s _
  rw [show stabilizedNat f ⁻¹' s = ⋃ j : s, stabilizedNat f ⁻¹' {j.1} by
    ext w
    simp]
  exact MeasurableSet.iUnion (fun j => hpre j.1)


variable {V E : Type*} [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)]
variable [MeasurableSingletonClass (E ⊕ V)]

private theorem measurable_meshObservable (M : ℕ) {A : Type*} [MeasurableSpace A]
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

theorem orderedFK_tendsto_stable_path (src dst : E → V)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g)
    (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1)
    (hS : ∀ e : E, (r:ℝ)*(p (.inl e):ℝ) = 2*J e)
    (hT : ∀ x : V, (r:ℝ)*(p (.inr x):ℝ) = g)
    (F : (M : ℕ) → (GraphFKEdge V E M → Bool) → ℝ)
    (Finf : PoissonIIDMarks ((E ⊕ V) × ℝ) → ℝ) (hF : ∀ M a, |F M a| ≤ 1)
    (hStable : ∀ᵐ w ∂markedPoissonCircleLaw r p, ∀ᶠ M : ℕ in atTop,
      F M (graphPoissonSampleOpen w.2 M) = Finf w) :
    Tendsto (fun M : ℕ => fkFreeAverage (graphFKSrc src) (graphFKDst dst) (graphFKCoupling M J g) (F M))
      atTop (𝓝 (commonPoissonFKMean (markedPoissonCircleLaw r p)
        (circleGraphMarkedClusters src dst ∅) Finf)) := by
  let Ω := PoissonIIDMarks ((E ⊕ V) × ℝ)
  let μ := markedPoissonCircleLaw r p
  let _ : IsProbabilityMeasure μ := markedPoissonCircle_isProbabilityMeasure r p hp
  let N : Ω → ℕ := fun w => w.1
  let k (M : ℕ) (w : Ω) := graphMeshClusters M src dst (graphPoissonSampleOpen w.2 M)
  let kC := circleGraphMarkedClusters src dst ∅
  let kInf := stabilizedNat k
  let f (M : ℕ) (w : Ω) := F M (graphPoissonSampleOpen w.2 M)
  have hk (M : ℕ) : Measurable (k M) := measurable_meshObservable M (graphMeshClusters M src dst)
  have hf (M : ℕ) : Measurable (f M) := measurable_meshObservable M (F M)
  have hB (M : ℕ) (w : Ω) : k M w ≤ Fintype.card V+N w := graphPoissonSample_cluster_bound M src dst w.2
  have hObs := graphPoissonSample_observations_eventually src dst r p hp ∅ (by simp)
  have hKC : kInf =ᵐ[μ] kC := by
    filter_upwards [hObs] with w hw
    exact stabilizedNat_eq k w (kC w) (hw.mono fun _ h => h.1)
  have hStab : ∀ᵐ w ∂μ, ∀ᶠ M in atTop, k M w = kInf w ∧ f M w = Finf w := by
    filter_upwards [hKC,hObs,hStable] with w he hw hf'
    filter_upwards [hw,hf'] with M hK hF'
    exact ⟨hK.1.trans he.symm,hF'⟩
  have hBInf : ∀ᵐ w ∂μ, kInf w ≤ Fintype.card V+N w := by
    filter_upwards [hStab] with w hw
    obtain ⟨M,hM,_⟩ := hw.exists
    exact hM ▸ hB M w
  have hDCT := tendsto_commonPoissonFKMean μ r N (markedPoissonCircle_total_hasLaw r p hp)
    (Fintype.card V) k kInf f Finf hk (measurable_stabilizedNat k hk) hf
    (fun M => ae_of_all _ (hB M)) hBInf (fun M => ae_of_all _ fun w => hF M _) hStab
  have hLim : commonPoissonFKMean μ kInf Finf = commonPoissonFKMean μ kC Finf := by
    unfold commonPoissonFKMean
    congr 1
    · apply integral_congr_ae
      filter_upwards [hKC] with w hw
      rw [hw]
    · apply integral_congr_ae
      filter_upwards [hKC] with w hw
      rw [hw]
  rw [hLim] at hDCT
  let A (M : ℕ) := fkFreeAverage (graphFKSrc src) (graphFKDst dst) (graphFKCoupling M J g) (F M)
  let B (M : ℕ) := graphMeshReweightedMean M src dst (graphMeshPoissonOpen M J g) (F M)
  have hDiff : Tendsto (fun M => A M - B M) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (graphMesh_fk_expectation_poisson_comparison src dst J hJ g hg F hF)
  have hGrid (M : ℕ) : commonPoissonFKMean μ (k M) (f M) = B M :=
    graphPoissonSampleOpen_reweightedMean M src dst J g r p hp hS hT (F M)
  have hBlim : Tendsto B atTop (𝓝 (commonPoissonFKMean μ kC Finf)) := hDCT.congr hGrid
  simpa [A,B,Pi.add_def] using hDiff.add hBlim

end TFIMCKG
