module
public import TFIMCKG.OrderedGhostLineIntegral

/-! Endpoint positivity for a literal intrinsic strip failure, from
the positive mass of the empty marked sample. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter
open scoped Classical BigOperators Topology NNReal

variable {V E : Type*} [Fintype V] [Fintype E]
variable [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)]

private theorem measurable_ghostPositive_mesh (M : ℕ)
    (f : (GraphFKEdge V E M → Bool) → ℝ) :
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

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
private theorem ghostPositive_mesh_noCross {M : ℕ} (src dst : E → V) (H : E → Bool)
    (A B : V → Prop) (hAB : ∀ x, A x → ¬ B x) (a : GraphFKEdge V E M → Bool)
    (hsp : ∀ e t, a (.inl (e,t)) = false) : ¬meshMaskedColumnCross src dst H A B a := by
  rintro ⟨x,y,hx,hy,hxy⟩
  let c (z : GraphFKVertex V M) := decide (z.1 = x.1)
  have hC : fkColorCompatible (graphFKSrc src) (graphFKDst dst) (maskedGraphMesh H a) c := by
    intro e he
    rcases e with ⟨e,t⟩|⟨z,t⟩
    · simp [maskedGraphMesh,hsp] at he
    · rfl
  have hh : c x = c y := fkIntrinsicConnected_color_eq hC hxy
  have hEq : y.1 = x.1 := by
    change decide (x.1 = x.1) = decide (y.1 = x.1) at hh
    exact of_decide_eq_true (hh.symm.trans (decide_eq_true rfl))
  exact hAB x.1 hx (hEq ▸ hy)

/-- A true normalized Poisson strip-failure probability is positive,
even though it can be exponentially small in the finite domain. -/
theorem circleMaskedColumn_noCross_weighted_pos (src dst : E → V) (H : E → Bool)
    (A B : V → Prop) (hAB : ∀ x, A x → ¬ B x) (P : Set V)
    (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1)
    (Q : Finset ℝ) (hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1) :
    0 < commonPoissonFKMean (markedPoissonCircleLaw r p)
      (circleGraphUnpinnedClusters src dst P Q)
      (fun w => if ¬circleMaskedColumnCross src dst H A B Q w then 1 else 0) := by
  let Ω := PoissonIIDMarks ((E ⊕ V) × ℝ)
  let μ := markedPoissonCircleLaw r p
  let _ : IsProbabilityMeasure μ := markedPoissonCircle_isProbabilityMeasure r p hp
  let N : Ω → ℕ := fun w => w.1
  have hN := markedPoissonCircle_total_hasLaw r p hp
  let k (w : Ω) := circleGraphUnpinnedClusters src dst P Q w
  let W (w : Ω) : ℝ := 2^(k w)
  let F (w : Ω) : ℝ := if ¬circleMaskedColumnCross src dst H A B Q w then 1 else 0
  let kM (M : ℕ) (w : Ω) := graphMeshUnpinnedClusters M src dst P (graphPoissonSampleOpen w.2 M)
  let WM (M : ℕ) (w : Ω) : ℝ := 2^(kM M w)
  let FM (M : ℕ) (w : Ω) : ℝ :=
    if ¬meshMaskedColumnCross src dst H A B (graphPoissonSampleOpen w.2 M) then 1 else 0
  have hK := graphMeshUnpinnedClusters_eventually src dst P r p hp Q hQ
  have hF := graphPoissonSample_strip_eventually src dst H A B r p hp Q hQ
  have hmW (M : ℕ) : Measurable (WM M) :=
    measurable_ghostPositive_mesh M (fun a => (2:ℝ)^graphMeshUnpinnedClusters M src dst P a)
  have hmF (M : ℕ) : Measurable (FM M) :=
    measurable_ghostPositive_mesh M (fun a => if ¬meshMaskedColumnCross src dst H A B a then 1 else 0)
  have hmw : AEMeasurable W μ := by
    apply aemeasurable_of_tendsto_metrizable_ae' (fun M => (hmW M).aemeasurable)
    filter_upwards [hK] with w hw
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hw] with M hh
    exact congrArg (fun a : ℕ => (2:ℝ)^a) hh.symm
  have hmf : AEMeasurable F μ := by
    apply aemeasurable_of_tendsto_metrizable_ae' (fun M => (hmF M).aemeasurable)
    filter_upwards [hF] with w hw
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hw] with M hh
    dsimp [F,FM]
    rw [hh]
  let Dom (w : Ω) : ℝ := (2:ℝ)^(Fintype.card V) * (2:ℝ)^(N w)
  have hDom : Integrable Dom μ :=
    (hN.integrable_comp (poissonMeasure_powMoment r 2 (by norm_num)).1).const_mul _
  have hW : ∀ᵐ w ∂μ, ‖W w‖ ≤ Dom w := by
    filter_upwards [hK] with w hw
    obtain ⟨M,hM⟩ := hw.exists
    have hh := (graphMeshUnpinnedClusters_le M src dst P _).trans (graphPoissonSample_cluster_bound M src dst w.2)
    change kM M w ≤ Fintype.card V+N w at hh
    change kM M w = k w at hM
    have hb := hM ▸ hh
    simp only [W,Dom,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k w),← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hb
  have hiW : Integrable W μ := hDom.mono' hmw.aestronglyMeasurable hW
  have hiF : Integrable (fun w => W w*F w) μ := by
    refine hDom.mono' (hmw.mul hmf).aestronglyMeasurable ?_
    filter_upwards [hW] with w hw
    unfold F
    split <;> simp_all
    positivity
  have hden : (1:ℝ) ≤ ∫ w, W w ∂μ := by
    have hh : ∀ᵐ w ∂μ, (1:ℝ) ≤ W w := ae_of_all _ (fun _ => one_le_pow₀ (by norm_num))
    simpa using integral_mono_ae (integrable_const 1) hiW hh
  let Z := N ⁻¹' ({0} : Set ℕ)
  have hmz : MeasurableSet Z := measurable_poissonIIDTotal (measurableSet_singleton 0)
  have hZ : 0 < μ.real Z := by
    change 0 < μ.real (N ⁻¹' {0})
    rw [measureReal_def,← Measure.map_apply measurable_poissonIIDTotal (measurableSet_singleton 0),
      hN.map_eq,← measureReal_def,poissonMeasure_real_singleton]
    simp [Real.exp_pos]
  have hnum : μ.real Z ≤ ∫ w, W w*F w ∂μ := by
    rw [← integral_indicator_one hmz]
    apply integral_mono_ae ((integrable_const (1:ℝ)).indicator hmz) hiF
    filter_upwards [hF] with w hw
    by_cases hz : w ∈ Z
    · obtain ⟨M,hM⟩ := hw.exists
      have hz' : w.1 = 0 := hz
      have hs (e : E) (t : Fin (M+1)) : graphPoissonSampleOpen w.2 M (.inl (e,t)) = false := by
        rcases w with ⟨n,w⟩
        change n = 0 at hz'
        subst n
        simp [graphPoissonSampleOpen,markedOpen,circleSampleGridBits,markAllocationCounts]
      have hn := ghostPositive_mesh_noCross src dst H A B hAB _ hs
      simp only [Set.indicator_of_mem hz,F,ite_eq_left (hM.not.mp hn),mul_one]
      exact one_le_pow₀ (by norm_num)
    · rw [Set.indicator_of_notMem hz]
      unfold F
      split <;> positivity
  exact div_pos (hZ.trans_le hnum) (by linarith)

section Actual
variable {H : Type*} [Fintype H]
variable [MeasurableSpace ((E ⊕ H) ⊕ (V ⊕ Unit))]
variable [MeasurableSingletonClass ((E ⊕ H) ⊕ (V ⊕ Unit))]

omit [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
theorem ghostContinuumLineNoCross_pos (s d : E → V) (line : H → V)
    (J : E → ℝ) (D : H → ℝ) (g : ℝ) (mask : E → Bool) (A B : V → Prop) (t : ℝ)
    (hAB : ∀ x, A x → ¬ B x) (hJ : ∀ e, 0 ≤ J e) (hD : ∀ x, 0 ≤ D x)
    (hg : 0 < g) (ht : 0 ≤ t) :
    0 < ghostContinuumLineNoCross s d line J D g mask A B t hJ hD hg.le ht := by
  let J' := Sum.elim J (fun h => t*D h)
  have hJ' (e : E ⊕ H) : 0 ≤ J' e := by
    rcases e with e|h
    · exact hJ e
    · exact mul_nonneg ht (hD h)
  let r := graphPoissonTotalIntensity (V := V ⊕ Unit) J' hJ' g hg.le
  let p (e : (E ⊕ H) ⊕ (V ⊕ Unit)) := graphPoissonMarkIntensity J' hJ' g hg.le e / r
  have hr : 0 < r := by
    have hh := Finset.single_le_sum (s := (Finset.univ : Finset ((E ⊕ H) ⊕ (V ⊕ Unit))))
      (f := graphPoissonMarkIntensity J' hJ' g hg.le) (fun _ _ => zero_le)
      (Finset.mem_univ (.inr (.inr ())))
    exact (show 0 < (⟨g,hg.le⟩ : ℝ≥0) from hg).trans_le hh
  have hp : ∑ i, p i = 1 := by
    simp only [p,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hr.ne'
  have he : ∀ x : V ⊕ Unit, Sum.elim A (fun _ => False) x → ¬Sum.elim B (fun _ => False) x := by
    rintro (x|x) hx
    · exact hAB x hx
    · exact False.elim hx
  exact circleMaskedColumn_noCross_weighted_pos (ghostFieldGraphSrc s line) (ghostFieldGraphDst d)
    (Sum.elim mask (fun _ => false)) (Sum.elim A (fun _ => False))
    (Sum.elim B (fun _ => False)) he {Sum.inr ()} r p hp ∅ (by simp)

end Actual
end TFIMCKG
