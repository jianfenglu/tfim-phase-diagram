module

public import TFIMCKG.OrderedPoissonGraphLaw

/-! Normalized continuum FK convergence for literal positive-field
finite multigraphs and two arbitrary bounded-time query endpoints. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory ProbabilityTheory Filter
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


variable {V E : Type*} [Fintype V] [Fintype E]
variable [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)]

/-- The exact real phase list combines all Poisson marks and arbitrary
fixed observation times and appends the unmarked end of the circle. -/
def circleGraphTimeSet (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) (Q : Finset ℝ) : Finset ℝ :=
  Q ∪ Finset.univ.image (fun j : Fin w.1 => (w.2 j).2)

def circleGraphPhases (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) (Q : Finset ℝ) :
    Fin (circleGraphTimeSet w Q).card → ℝ :=
  (circleGraphTimeSet w Q).orderEmbOfFin rfl

def circleGraphTimeIndex (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) (Q : Finset ℝ)
    (q : ℝ) (hq : q ∈ Q) : Fin (circleGraphTimeSet w Q).card :=
  ((circleGraphTimeSet w Q).orderIsoOfFin rfl).symm ⟨q,Finset.mem_union_left _ hq⟩

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
private theorem circleGraphTimeIndex_eq (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) (Q : Finset ℝ)
    (q : ℝ) (hq : q ∈ Q) : circleGraphPhases w Q (circleGraphTimeIndex w Q q hq) = q := by
  let o := (circleGraphTimeSet w Q).orderIsoOfFin (k := (circleGraphTimeSet w Q).card) rfl
  let u : circleGraphTimeSet w Q := ⟨q,Finset.mem_union_left _ hq⟩
  exact congrArg Subtype.val (o.apply_symm_apply u)

def circleGraphMarkedClusters (src dst : E → V) (Q : Finset ℝ)
    (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) : ℕ :=
  Nat.card (Quotient (fkClusterSetoid (markedSrc src)
    (markedDst dst (fun i : Fin ((circleGraphTimeSet w Q).card+1) => i+1))
    (graphPoissonMarkedOpen w.2 (Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1))))

def circleGraphMarkedConnected (src dst : E → V) (Q : Finset ℝ) (x y : V)
    (q u : ℝ) (hq : q ∈ Q) (hu : u ∈ Q) (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) : Prop :=
  fkIntrinsicConnected (markedSrc src)
    (markedDst dst (fun i : Fin ((circleGraphTimeSet w Q).card+1) => i+1))
    (graphPoissonMarkedOpen w.2 (Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1))
    (x,(circleGraphTimeIndex w Q q hq).castSucc)
    (y,(circleGraphTimeIndex w Q u hu).castSucc)

abbrev CircleGraphQuery (V : Type*) (Q : Finset ℝ) := V × {q : ℝ // q ∈ Q}

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
def meshCircleQueries (M : ℕ) (src dst : E → V) (Q : Finset ℝ)
    (a : GraphFKEdge V E M → Bool) (u v : CircleGraphQuery V Q) : Bool :=
  decide (fkIntrinsicConnected (graphFKSrc src) (graphFKDst dst) a
    (u.1, halfOpenCircleCell M u.2.1) (v.1, halfOpenCircleCell M v.2.1))

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
def markedCircleQueries (src dst : E → V) (Q : Finset ℝ)
    (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) (u v : CircleGraphQuery V Q) : Bool :=
  decide (circleGraphMarkedConnected src dst Q u.1 v.1 u.2.1 v.2.1 u.2.2 v.2.2 w)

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

omit [MeasurableSingletonClass (E ⊕ V)] in
/-- The very same continuum sample stabilizes its cluster count and all
finite endpoint queries, simultaneously. The exact phase partition is
specified deterministically by the sorted mark/endpoint times. -/
theorem graphPoissonSample_observations_eventually (src dst : E → V)
    (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1)
    (Q : Finset ℝ) (hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1) :
    ∀ᵐ w ∂markedPoissonCircleLaw r p, ∀ᶠ M : ℕ in atTop,
      graphMeshClusters M src dst (graphPoissonSampleOpen w.2 M) =
        circleGraphMarkedClusters src dst Q w ∧
      meshCircleQueries M src dst Q (graphPoissonSampleOpen w.2 M) =
        markedCircleQueries src dst Q w := by
  filter_upwards [markedPoissonCircle_ae_timeSupport r p hp Q] with w hw
  let S := circleGraphTimeSet w Q
  let t := circleGraphPhases w Q
  have hsur : Set.range t = S := S.range_orderEmbOfFin rfl
  have ht (i : Fin S.card) : t i ∈ Set.Ico (0:ℝ) 1 := by
    have hi : t i ∈ S := S.orderEmbOfFin_mem rfl i
    rcases Finset.mem_union.mp hi with h|h
    · exact hQ _ h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact hj ▸ (hw j).1
  have hmark (j : Fin w.1) : (w.2 j).2 ∈ Set.range t := by
    rw [hsur]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  let t' := Fin.snoc (α := fun _ => ℝ) t 1
  let bridge := fun e : E × Fin (S.card+1) => circleSampleMarkedBits w.2 t' (.inl e.1,e.2)
  let death := fun e : V × Fin (S.card+1) => circleSampleMarkedBits w.2 t' (.inr e.1,e.2)
  filter_upwards [eventually_circleSampleGridBits_eq_marked w.2 t
    (S.orderEmbOfFin rfl).strictMono ht (fun j => hmark j)] with M ⟨m,hm,hmax,hcell,hgrid⟩
  have he : graphPoissonSampleOpen w.2 M = markedOpen (meshMarkedBits m bridge) (meshMarkedBits m death) := by
    unfold graphPoissonSampleOpen
    rw [hgrid]
    rfl
  have hs : graphFKSrc (M := M) src = markedSrc (P := Fin (M+1)) src := by
    funext e
    rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  have hd : graphFKDst (M := M) dst = markedDst dst (fun i : Fin (M+1) => i+1) := by
    funext e
    rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  constructor
  · unfold graphMeshClusters circleGraphMarkedClusters
    rw [← Nat.card_eq_fintype_card,he,hs,hd]
    exact fkUniformMesh_markedClusterCount m hm hmax src dst bridge death
  · funext u v
    unfold meshCircleQueries markedCircleQueries circleGraphMarkedConnected
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    let i := circleGraphTimeIndex w Q u.2.1 u.2.2
    let j := circleGraphTimeIndex w Q v.2.1 v.2.2
    have hi : m i.castSucc = halfOpenCircleCell M u.2.1 := by
      rw [hcell i]
      exact congrArg (halfOpenCircleCell M) (circleGraphTimeIndex_eq w Q _ u.2.2)
    have hj : m j.castSucc = halfOpenCircleCell M v.2.1 := by
      rw [hcell j]
      exact congrArg (halfOpenCircleCell M) (circleGraphTimeIndex_eq w Q _ v.2.2)
    rw [← hi,← hj,he,hs,hd]
    have hphase (k : Fin (S.card+1)) : ((meshMarkedEquiv m hm hmax).symm (m k)).1 = k := by
      have he' : (meshMarkedEquiv m hm hmax) ⟨k,Fin.last _⟩ = m k := meshMarkedEmbed_last m hm k
      rw [← he',Equiv.symm_apply_apply]
    have h := fkUniformMesh_markedConnected_iff m hm hmax src dst bridge death u.1 v.1
      (m i.castSucc) (m j.castSucc)
    rwa [hphase,hphase] at h

/-- For the actual finite FK laws, the normalized expectation of any
bounded functional of finitely many endpoint connections converges to the
same expectation under the literal marked Poisson FK path law. All
nontrivial weights are the actual cluster fugacity. -/
theorem graphMesh_fk_tendsto_marked_circle (src dst : E → V)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g)
    (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1)
    (hS : ∀ e : E, (r:ℝ)*(p (.inl e):ℝ) = 2*J e)
    (hT : ∀ x : V, (r:ℝ)*(p (.inr x):ℝ) = g)
    (Q : Finset ℝ) (hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1)
    (F : (CircleGraphQuery V Q → CircleGraphQuery V Q → Bool) → ℝ)
    (hF : ∀ a, |F a| ≤ 1) :
    Tendsto (fun M : ℕ =>
        fkFreeAverage (graphFKSrc src) (graphFKDst dst) (graphFKCoupling M J g)
          (fun a => F (meshCircleQueries M src dst Q a))) atTop
      (𝓝 (commonPoissonFKMean (markedPoissonCircleLaw r p) (circleGraphMarkedClusters src dst Q)
        (fun w => F (markedCircleQueries src dst Q w)))) := by
  let Ω := PoissonIIDMarks ((E ⊕ V) × ℝ)
  let μ := markedPoissonCircleLaw r p
  let _ : IsProbabilityMeasure μ := markedPoissonCircle_isProbabilityMeasure r p hp
  let N : Ω → ℕ := fun w => w.1
  let k (M : ℕ) (w : Ω) := graphMeshClusters M src dst (graphPoissonSampleOpen w.2 M)
  let kC := circleGraphMarkedClusters src dst Q
  let kInf := stabilizedNat k
  let f (M : ℕ) (w : Ω) := F (meshCircleQueries M src dst Q (graphPoissonSampleOpen w.2 M))
  let fInf (w : Ω) := F (markedCircleQueries src dst Q w)
  have hk (M : ℕ) : Measurable (k M) := measurable_meshObservable M (graphMeshClusters M src dst)
  have hf (M : ℕ) : Measurable (f M) := measurable_meshObservable M (fun a => F (meshCircleQueries M src dst Q a))
  have hB (M : ℕ) (w : Ω) : k M w ≤ Fintype.card V+N w :=
    graphPoissonSample_cluster_bound M src dst w.2
  have hObs := graphPoissonSample_observations_eventually src dst r p hp Q hQ
  have hKC : kInf =ᵐ[μ] kC := by
    filter_upwards [hObs] with w hw
    exact stabilizedNat_eq k w (kC w) (hw.mono fun _ h => h.1)
  have hStab : ∀ᵐ w ∂μ, ∀ᶠ M in atTop, k M w = kInf w ∧ f M w = fInf w := by
    filter_upwards [hKC,hObs] with w he hw
    filter_upwards [hw] with M ⟨hK,hQ'⟩
    exact ⟨hK.trans he.symm,congrArg F hQ'⟩
  have hBInf : ∀ᵐ w ∂μ, kInf w ≤ Fintype.card V+N w := by
    filter_upwards [hStab] with w hw
    obtain ⟨M,hM,_⟩ := hw.exists
    exact hM ▸ hB M w
  have hDCT := tendsto_commonPoissonFKMean μ r N (markedPoissonCircle_total_hasLaw r p hp)
    (Fintype.card V) k kInf f fInf hk (measurable_stabilizedNat k hk) hf
    (fun M => ae_of_all _ (hB M)) hBInf (fun M => ae_of_all _ fun _ => hF _)
    hStab
  have hLim : commonPoissonFKMean μ kInf fInf = commonPoissonFKMean μ kC fInf := by
    unfold commonPoissonFKMean
    congr 1
    · apply integral_congr_ae
      filter_upwards [hKC] with w hw
      rw [hw]
    · apply integral_congr_ae
      filter_upwards [hKC] with w hw
      rw [hw]
  rw [hLim] at hDCT
  let A (M : ℕ) := fkFreeAverage (graphFKSrc src) (graphFKDst dst) (graphFKCoupling M J g)
    (fun a => F (meshCircleQueries M src dst Q a))
  let B (M : ℕ) := graphMeshReweightedMean M src dst (graphMeshPoissonOpen M J g)
    (fun a => F (meshCircleQueries M src dst Q a))
  have hDiff : Tendsto (fun M => A M - B M) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (graphMesh_fk_expectation_poisson_comparison src dst J hJ g hg
        (fun M a => F (meshCircleQueries M src dst Q a)) (fun M a => hF _))
  have hGrid (M : ℕ) : commonPoissonFKMean μ (k M) (f M) = B M :=
    graphPoissonSampleOpen_reweightedMean M src dst J g r p hp hS hT
      (fun a => F (meshCircleQueries M src dst Q a))
  have hBlim : Tendsto B atTop (𝓝 (commonPoissonFKMean μ kC fInf)) :=
    hDCT.congr hGrid
  simpa [A,B,Pi.add_def] using hDiff.add hBlim

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
def graphPoissonMarkIntensity (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 ≤ g) :
    E ⊕ V → ℝ≥0
  | .inl e => ⟨2*J e,by positivity [hJ e]⟩
  | .inr _ => ⟨g,hg⟩

def graphPoissonTotalIntensity (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 ≤ g) : ℝ≥0 :=
  ∑ c, graphPoissonMarkIntensity (V := V) J hJ g hg c

def graphPoissonPhysicalLaw (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 ≤ g) :
    Measure (PoissonIIDMarks ((E ⊕ V) × ℝ)) :=
  let r := graphPoissonTotalIntensity (V := V) J hJ g hg
  let p := fun c => graphPoissonMarkIntensity J hJ g hg c / r
  markedPoissonCircleLaw r p

omit [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
private theorem graphPoissonPhysicalIntensity_pos [Nonempty V]
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g) :
    0 < graphPoissonTotalIntensity (V := V) J hJ g hg.le := by
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (E ⊕ V)))
    (f := graphPoissonMarkIntensity J hJ g hg.le) (fun _ _ => zero_le)
    (Finset.mem_univ (.inr (Classical.choice ‹Nonempty V›)))
  exact (show 0 < (⟨g,hg.le⟩ : ℝ≥0) from hg).trans_le h

/-- Fixed-volume positive-field FK path limit with the actual mark rates
2J(e) for each bridge (including ghost edges) and g for each death.
The clock is rescaled to a unit circle. No limit or equilibrium property
is a hypothesis. -/
theorem graphMesh_fk_tendsto_physical_circle [Nonempty V] (src dst : E → V)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g)
    (Q : Finset ℝ) (hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1)
    (F : (CircleGraphQuery V Q → CircleGraphQuery V Q → Bool) → ℝ)
    (hF : ∀ a, |F a| ≤ 1) :
    Tendsto (fun M : ℕ =>
        fkFreeAverage (graphFKSrc src) (graphFKDst dst) (graphFKCoupling M J g)
          (fun a => F (meshCircleQueries M src dst Q a))) atTop
      (𝓝 (commonPoissonFKMean (graphPoissonPhysicalLaw J hJ g hg.le)
        (circleGraphMarkedClusters src dst Q) (fun w => F (markedCircleQueries src dst Q w)))) := by
  let r := graphPoissonTotalIntensity (V := V) J hJ g hg.le
  let p (c : E ⊕ V) := graphPoissonMarkIntensity J hJ g hg.le c / r
  have hr : r ≠ 0 := (graphPoissonPhysicalIntensity_pos (V := V) J hJ g hg).ne'
  have hp : ∑ i, p i = 1 := by
    simp only [p,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hr
  have he (c : E ⊕ V) : r*p c = graphPoissonMarkIntensity J hJ g hg.le c := by
    simp [p,mul_div_assoc',mul_comm,mul_div_cancel_right₀ _ hr]
  apply graphMesh_fk_tendsto_marked_circle src dst J hJ g hg r p hp
  · intro e
    rw [← NNReal.coe_mul,he]
    rfl
  · intro x
    rw [← NNReal.coe_mul,he]
    rfl
  · exact hQ
  · exact hF

end TFIMCKG
