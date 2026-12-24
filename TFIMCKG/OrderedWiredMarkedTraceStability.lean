module
public import TFIMCKG.OrderedInfiniteFKColorCylinders
public import TFIMCKG.OrderedPoissonPinnedLimit

/-! Time subdivision preserves both the observed intrinsic partition
and each observation's connection to the entire pinned column.
The latter is not connection to a chosen time slice of that column. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology NNReal BigOperators

variable {V E : Type*}

def orderedFKHitsPin (s d : E→V) (a : E→Bool) (P : Set V) (x : V) : Prop :=
  ∃ y∈P, fkIntrinsicConnected s d a x y

def orderedFKPinnedTrace {I : Type*} (s d : E→V) (a : E→Bool)
    (P : Set V) (x : I→V) : OrderedFKColorTrace I :=
  (fun i j=>decide (fkIntrinsicConnected s d a (x i) (x j)),
    fun i=>decide (orderedFKHitsPin s d a P (x i)))

theorem orderedMesh_hitsColumn_iff_phase {L M : ℕ}
    (m : Fin (L+1)→Fin (M+1)) (hm : StrictMono m)
    (hmax : m (Fin.last L)=Fin.last M) (s d : E→V)
    (br : E×Fin (L+1)→Bool) (de : V×Fin (L+1)→Bool)
    (P : Set V) (x : V) (i : Fin (M+1)) :
    orderedFKHitsPin (markedSrc s) (markedDst d (fun t : Fin (M+1)=>t+1))
      (markedOpen (meshMarkedBits m br) (meshMarkedBits m de)) (Prod.fst ⁻¹' P) (x,i) ↔
    orderedFKHitsPin (markedSrc s) (markedDst d (fun t : Fin (L+1)=>t+1))
      (markedOpen br de) (Prod.fst ⁻¹' P) (x,((meshMarkedEquiv m hm hmax).symm i).1) := by
  let e := meshMarkedEquiv m hm hmax
  constructor
  · rintro ⟨⟨y,j⟩,hj,h⟩
    exact ⟨(y,(e.symm j).1),hj,(fkUniformMesh_markedConnected_iff m hm hmax s d br de x y i j).mp h⟩
  · rintro ⟨⟨y,j⟩,hj,h⟩
    let j' := e ⟨j,0⟩
    refine ⟨(y,j'),hj,(fkUniformMesh_markedConnected_iff m hm hmax s d br de x y i j').mpr ?_⟩
    simpa only [j',e,Equiv.symm_apply_apply] using h

variable [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)]

def orderedMeshPinnedTrace (M : ℕ) (s d : E→V) (P : Set V) (Q : Finset ℝ)
    (a : GraphFKEdge V E M→Bool) : OrderedFKColorTrace (CircleGraphQuery V Q) :=
  orderedFKPinnedTrace (graphFKSrc s) (graphFKDst d) a (Prod.fst ⁻¹' P)
    (fun u=>(u.1,halfOpenCircleCell M u.2.val))

def orderedCirclePinnedTrace (s d : E→V) (P : Set V) (Q : Finset ℝ)
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) : OrderedFKColorTrace (CircleGraphQuery V Q) :=
  orderedFKPinnedTrace (markedSrc s)
    (markedDst d (fun i : Fin ((circleGraphTimeSet w Q).card+1)=>i+1))
    (graphPoissonMarkedOpen w.2 (Fin.snoc (α:=fun _=>ℝ) (circleGraphPhases w Q) 1))
    (Prod.fst ⁻¹' P) (fun u=>(u.1,(circleGraphTimeIndex w Q u.2.val u.2.property).castSucc))

omit [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)] in
private theorem orderedWired_circleGraphTimeIndex_eq (w : PoissonIIDMarks ((E⊕V)×ℝ))
    (Q : Finset ℝ) (q : ℝ) (hq : q∈Q) :
    circleGraphPhases w Q (circleGraphTimeIndex w Q q hq)=q := by
  let o := (circleGraphTimeSet w Q).orderIsoOfFin (k:=(circleGraphTimeSet w Q).card) rfl
  let u : circleGraphTimeSet w Q := ⟨q,Finset.mem_union_left _ hq⟩
  exact congrArg Subtype.val (o.apply_symm_apply u)

theorem orderedPoisson_pinnedTrace_eventually (s d : E→V) (P : Set V)
    (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ i,p i=1)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1) :
    ∀ᵐ w ∂markedPoissonCircleLaw r p, ∀ᶠ M : ℕ in atTop,
      orderedMeshPinnedTrace M s d P Q (graphPoissonSampleOpen w.2 M)=
        orderedCirclePinnedTrace s d P Q w := by
  filter_upwards [markedPoissonCircle_ae_timeSupport r p hp Q,
    graphPoissonSample_observations_eventually s d r p hp Q hQ] with w hw hPair
  let S := circleGraphTimeSet w Q
  let t := circleGraphPhases w Q
  have hsur : Set.range t=S := S.range_orderEmbOfFin rfl
  have ht (i : Fin S.card) : t i∈Set.Ico (0:ℝ) 1 := by
    have hi : t i∈S := S.orderEmbOfFin_mem rfl i
    rcases Finset.mem_union.mp hi with h|h
    · exact hQ _ h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact hj ▸ (hw j).1
  have hmark (j : Fin w.1) : (w.2 j).2∈Set.range t := by
    rw [hsur]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  let t' := Fin.snoc (α:=fun _=>ℝ) t 1
  let br := fun e : E×Fin (S.card+1)=>circleSampleMarkedBits w.2 t' (.inl e.1,e.2)
  let de := fun e : V×Fin (S.card+1)=>circleSampleMarkedBits w.2 t' (.inr e.1,e.2)
  filter_upwards [hPair,eventually_circleSampleGridBits_eq_marked w.2 t
    (S.orderEmbOfFin rfl).strictMono ht hmark] with M ⟨_,hPairM⟩ ⟨m,hm,hmax,hcell,hgrid⟩
  have hO : graphPoissonSampleOpen w.2 M =
      markedOpen (meshMarkedBits m br) (meshMarkedBits m de) := by
    unfold graphPoissonSampleOpen
    rw [hgrid]
    rfl
  have hs : graphFKSrc (M:=M) s=markedSrc (P:=Fin (M+1)) s := by funext e; cases e <;> rfl
  have hd : graphFKDst (M:=M) d=markedDst d (fun i : Fin (M+1)=>i+1) := by funext e; cases e <;> rfl
  apply Prod.ext
  · exact hPairM
  · funext u
    unfold orderedMeshPinnedTrace orderedCirclePinnedTrace orderedFKPinnedTrace
    dsimp only
    let i := circleGraphTimeIndex w Q u.2.val u.2.property
    have hi : m i.castSucc=halfOpenCircleCell M u.2.val := by
      rw [hcell i]
      exact congrArg (halfOpenCircleCell M) (orderedWired_circleGraphTimeIndex_eq w Q _ u.2.property)
    have hphase : ((meshMarkedEquiv m hm hmax).symm (m i.castSucc)).1=i.castSucc := by
      have he : (meshMarkedEquiv m hm hmax) ⟨i.castSucc,Fin.last _⟩=m i.castSucc :=
        meshMarkedEmbed_last m hm i.castSucc
      rw [←he,Equiv.symm_apply_apply]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [←hi,hO,hs,hd]
    simpa only [hphase,i,br,de,t',t,graphPoissonMarkedOpen] using
      orderedMesh_hitsColumn_iff_phase m hm hmax s d br de P u.1 (m i.castSucc)

private def wiredTraceStabilizedNat {Ω : Type*} (f : ℕ → Ω → ℕ) (w : Ω) : ℕ :=
  if h : ∃ v, ∀ᶠ m in atTop, f m w = v then h.choose else 0

private theorem wiredTraceStabilizedNat_eq {Ω : Type*} (f : ℕ → Ω → ℕ) (w : Ω) (v : ℕ)
    (h : ∀ᶠ m in atTop, f m w = v) : wiredTraceStabilizedNat f w = v := by
  have he : ∃ u, ∀ᶠ m in atTop, f m w = u := ⟨v,h⟩
  unfold wiredTraceStabilizedNat
  rw [dite_eq_left he]
  obtain ⟨m,a,b⟩ := (he.choose_spec.and h).exists
  exact a.symm.trans b

private theorem measurable_wiredTraceStabilizedNat {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℕ) (hf : ∀ m, Measurable (f m)) : Measurable (wiredTraceStabilizedNat f) := by
  let B := fun v : ℕ => {w | ∀ᶠ m in atTop, f m w = v}
  have hB (v : ℕ) : MeasurableSet (B v) := by
    have hset : B v = ⋃ k : ℕ, ⋂ m : ℕ, ⋂ _ : m ≥ k, (f m) ⁻¹' {v} := by
      ext w
      simp [B,Filter.eventually_atTop]
    rw [hset]
    exact MeasurableSet.iUnion (fun k => MeasurableSet.iInter (fun m =>
      MeasurableSet.iInter (fun _ : m ≥ k => hf m (measurableSet_singleton v))))
  have hpre (v : ℕ) : MeasurableSet (wiredTraceStabilizedNat f ⁻¹' {v}) := by
    let D := (⋃ j : ℕ, B j)ᶜ
    have hD : MeasurableSet D := (MeasurableSet.iUnion hB).compl
    have he : wiredTraceStabilizedNat f ⁻¹' {v} = B v ∪ (if v = 0 then D else ∅) := by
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
        simp [wiredTraceStabilizedNat_eq f w j hj,hmem,hnd]
      · have hd : w ∈ D := by simpa [D,B] using h
        have hb : w ∉ B v := fun hv => h ⟨v,hv⟩
        simp only [Set.mem_preimage,Set.mem_singleton_iff]
        rw [show wiredTraceStabilizedNat f w = 0 by unfold wiredTraceStabilizedNat; rw [dite_eq_right h]]
        simp [hb,hd,eq_comm]
    rw [he]
    exact (hB v).union (by split <;> simp [hD])
  intro s _
  rw [show wiredTraceStabilizedNat f ⁻¹' s = ⋃ j : s, wiredTraceStabilizedNat f ⁻¹' {j.1} by
    ext w
    simp]
  exact MeasurableSet.iUnion (fun j => hpre j.1)


private theorem orderedWiredTrace_measurable_meshObservable (M : ℕ) {A : Type*} [MeasurableSpace A]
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

/-- The true normalized pinned Poisson expectation of any bounded
fixed observation trace. The physical tilt is the existing count of
clusters avoiding the pinned columns. -/
theorem orderedWiredTrace_tendsto_marked
    (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (P : Set V) (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ i,p i=1)
    (hS : ∀ e : E,(r:ℝ)*(p (.inl e):ℝ)=2*J e)
    (hT : ∀ x : V,(r:ℝ)*(p (.inr x):ℝ)=g)
    (Q : Finset ℝ) (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (F : OrderedFKColorTrace (CircleGraphQuery V Q)→ℝ) (hF : ∀ a,|F a|≤1) :
    Tendsto (fun M : ℕ=>meshCountTiltedMean M (graphMeshTrotterOpen M J g)
        (graphMeshUnpinnedClusters M s d P) (fun a=>F (orderedMeshPinnedTrace M s d P Q a))) atTop
      (𝓝 (commonPoissonFKMean (markedPoissonCircleLaw r p) (circleGraphUnpinnedClusters s d P Q)
        (fun w=>F (orderedCirclePinnedTrace s d P Q w)))) := by
  let Ω := PoissonIIDMarks ((E⊕V)×ℝ)
  let μ := markedPoissonCircleLaw r p
  let _ : IsProbabilityMeasure μ := markedPoissonCircle_isProbabilityMeasure r p hp
  let N : Ω→ℕ := fun w=>w.1
  let K (M : ℕ) := graphMeshUnpinnedClusters M s d P
  let U (M : ℕ) (a : GraphFKEdge V E M→Bool) := F (orderedMeshPinnedTrace M s d P Q a)
  let k (M : ℕ) (w : Ω) := K M (graphPoissonSampleOpen w.2 M)
  let kC := circleGraphUnpinnedClusters s d P Q
  let kInf := wiredTraceStabilizedNat k
  let f (M : ℕ) (w : Ω) := U M (graphPoissonSampleOpen w.2 M)
  let fInf (w : Ω) := F (orderedCirclePinnedTrace s d P Q w)
  have hk (M : ℕ) : Measurable (k M) := orderedWiredTrace_measurable_meshObservable M (K M)
  have hf (M : ℕ) : Measurable (f M) := orderedWiredTrace_measurable_meshObservable M (U M)
  have hK (M : ℕ) (a : GraphFKEdge V E M→Bool) : K M a≤graphMeshClusters M s d a :=
    graphMeshUnpinnedClusters_le M s d P a
  have hB (M : ℕ) (w : Ω) : k M w≤Fintype.card V+N w :=
    (hK _ _).trans (graphPoissonSample_cluster_bound M s d w.2)
  have hCnt := graphMeshUnpinnedClusters_eventually s d P r p hp Q hQ
  have hObs := orderedPoisson_pinnedTrace_eventually s d P r p hp Q hQ
  have hKC : kInf=ᵐ[μ]kC := by
    filter_upwards [hCnt] with w hw
    exact wiredTraceStabilizedNat_eq k w (kC w) hw
  have hStab : ∀ᵐ w ∂μ,∀ᶠ M in atTop,k M w=kInf w ∧ f M w=fInf w := by
    filter_upwards [hKC,hCnt,hObs] with w he hw hv
    filter_upwards [hw,hv] with M hCntM hObsM
    exact ⟨hCntM.trans he.symm,congrArg F hObsM⟩
  have hBInf : ∀ᵐ w ∂μ,kInf w≤Fintype.card V+N w := by
    filter_upwards [hStab] with w hw
    obtain ⟨M,hM,_⟩ := hw.exists
    exact hM ▸ hB M w
  have hDCT := tendsto_commonPoissonFKMean μ r N (markedPoissonCircle_total_hasLaw r p hp)
    (Fintype.card V) k kInf f fInf hk (measurable_wiredTraceStabilizedNat k hk) hf
    (fun M=>ae_of_all _ (hB M)) hBInf (fun M=>ae_of_all _ (fun _=>hF _)) hStab
  have hLim : commonPoissonFKMean μ kInf fInf=commonPoissonFKMean μ kC fInf := by
    unfold commonPoissonFKMean
    congr 1
    · apply integral_congr_ae
      filter_upwards [hKC] with w hw
      rw [hw]
    · apply integral_congr_ae
      filter_upwards [hKC] with w hw
      rw [hw]
  rw [hLim] at hDCT
  let X (M : ℕ) := meshCountTiltedMean M (graphMeshTrotterOpen M J g) (K M) (U M)
  let Y (M : ℕ) := meshCountTiltedMean M (graphMeshPoissonOpen M J g) (K M) (U M)
  have hDiff : Tendsto (fun M=>X M-Y M) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (graphMesh_countTilted_comparison s d J hJ g hg K hK U (fun M a=>hF _))
  have hGrid (M : ℕ) : commonPoissonFKMean μ (k M) (f M)=Y M := by
    unfold commonPoissonFKMean Y meshCountTiltedMean
    change ((∫ w : Ω,(2:ℝ)^K M (graphPoissonSampleOpen w.2 M)*
      U M (graphPoissonSampleOpen w.2 M) ∂μ)/
        (∫ w : Ω,(2:ℝ)^K M (graphPoissonSampleOpen w.2 M) ∂μ))=_
    rw [graphPoissonSampleOpen_integral M J g r p hp hS hT (fun a=>(2:ℝ)^K M a*U M a),
      graphPoissonSampleOpen_integral M J g r p hp hS hT (fun a=>(2:ℝ)^K M a)]
  have hYlim : Tendsto Y atTop (𝓝 (commonPoissonFKMean μ kC fInf)) := hDCT.congr hGrid
  simpa [Pi.add_def] using hDiff.add hYlim

end TFIMCKG
