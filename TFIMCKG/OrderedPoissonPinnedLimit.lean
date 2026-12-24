module

public import TFIMCKG.OrderedPoissonPinnedComparison

/-! Actual plus-pinned continuum strip probabilities and the inherited
finite-volume pressure bound (with its precise magnetization premise). -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Topology NNReal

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

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] in
private theorem graphPoissonSample_ae_rep_of_support
    (Q : Finset ℝ) (hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1)
    (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) (hw : ∀ i : Fin w.1, (w.2 i).2 ∈ Set.Ico (0:ℝ) 1) :
    let L := (circleGraphTimeSet w Q).card
    let t := Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1
    ∀ᶠ M : ℕ in atTop, ∃ m : Fin (L+1) → Fin (M+1), ∃ _hm : StrictMono m,
      ∃ _hmax : m (Fin.last L) = Fin.last M,
      graphPoissonSampleOpen w.2 M =
        markedOpen (meshMarkedBits m (fun e : E × Fin (L+1) => circleSampleMarkedBits w.2 t (.inl e.1,e.2)))
          (meshMarkedBits m (fun e : V × Fin (L+1) => circleSampleMarkedBits w.2 t (.inr e.1,e.2))) := by
  dsimp only
  let S := circleGraphTimeSet w Q
  let t := circleGraphPhases w Q
  have hsur : Set.range t = S := S.range_orderEmbOfFin rfl
  have ht (i : Fin S.card) : t i ∈ Set.Ico (0:ℝ) 1 := by
    have hi : t i ∈ S := S.orderEmbOfFin_mem rfl i
    rcases Finset.mem_union.mp hi with h|h
    · exact hQ _ h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact hj ▸ hw j
  have hmark (j : Fin w.1) : (w.2 j).2 ∈ Set.range t := by
    rw [hsur]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  filter_upwards [eventually_circleSampleGridBits_eq_marked w.2 t
    (S.orderEmbOfFin rfl).strictMono ht (fun j => hmark j)] with M ⟨m,hm,hmax,_,hgrid⟩
  refine ⟨m,hm,hmax,?_⟩
  unfold graphPoissonSampleOpen
  rw [hgrid]
  rfl

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
def graphMeshUnpinnedClusters (M : ℕ) (src dst : E → V) (P : Set V)
    (a : GraphFKEdge V E M → Bool) : ℕ :=
  Nat.card (fkUnpinnedCluster (graphFKSrc src) (graphFKDst dst) a (Prod.fst ⁻¹' P))

omit [Fintype V] [Fintype E] [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
def circleGraphUnpinnedClusters (src dst : E → V) (P : Set V) (Q : Finset ℝ)
    (w : PoissonIIDMarks ((E ⊕ V) × ℝ)) : ℕ :=
  Nat.card (fkUnpinnedCluster (markedSrc src)
    (markedDst dst (fun i : Fin ((circleGraphTimeSet w Q).card+1) => i+1))
    (graphPoissonMarkedOpen w.2 (Fin.snoc (α := fun _ => ℝ) (circleGraphPhases w Q) 1))
    (Prod.fst ⁻¹' P))

omit [Fintype E] [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
theorem graphMeshUnpinnedClusters_le (M : ℕ) (src dst : E → V) (P : Set V)
    (a : GraphFKEdge V E M → Bool) :
    graphMeshUnpinnedClusters M src dst P a ≤ graphMeshClusters M src dst a := by
  unfold graphMeshUnpinnedClusters graphMeshClusters fkUnpinnedCluster
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

omit [MeasurableSingletonClass (E ⊕ V)] in
theorem graphMeshUnpinnedClusters_eventually (src dst : E → V) (P : Set V)
    (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1)
    (Q : Finset ℝ) (hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1) :
    ∀ᵐ w ∂markedPoissonCircleLaw r p, ∀ᶠ M : ℕ in atTop,
      graphMeshUnpinnedClusters M src dst P (graphPoissonSampleOpen w.2 M) =
        circleGraphUnpinnedClusters src dst P Q w := by
  filter_upwards [markedPoissonCircle_ae_timeSupport r p hp Q] with w hw
  filter_upwards [graphPoissonSample_ae_rep_of_support Q hQ w (fun j => (hw j).1)] with M
    ⟨m,hm,hmax,he⟩
  have hs : graphFKSrc (M := M) src = markedSrc (P := Fin (M+1)) src := by
    funext e
    rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  have hd : graphFKDst (M := M) dst = markedDst dst (fun i : Fin (M+1) => i+1) := by
    funext e
    rcases e with ⟨e,t⟩|⟨x,t⟩ <;> rfl
  unfold graphMeshUnpinnedClusters circleGraphUnpinnedClusters
  rw [he,hs,hd]
  exact fkUniformMesh_unpinnedClusterCount m hm hmax src dst _ _ P

omit [MeasurableSpace (E ⊕ V)] [MeasurableSingletonClass (E ⊕ V)] in
theorem graphMeshPinnedProbability_eq_countTilt (M : ℕ) (src dst : E → V)
    (lo hi : Finset V) (J : E → ℝ) (g : ℝ) (D : (GraphFKEdge V E M → Bool) → Prop) :
    fkPinnedEventProbability (graphFKSrc src) (graphFKDst dst) (graphPinColumns M lo)
      (graphPinColumns M hi) (graphFKCoupling M J g) D =
    meshCountTiltedMean M (graphMeshTrotterOpen M J g)
      (graphMeshUnpinnedClusters M src dst (↑lo ∪ ↑hi))
      (fun a => if D a then 1 else 0) := by
  have he : (↑(graphPinColumns M lo) ∪ ↑(graphPinColumns M hi) : Set (GraphFKVertex V M)) =
      Prod.fst ⁻¹' (↑lo ∪ ↑hi : Set V) := by
    ext z
    simp [graphPinColumns]
  have hB (a : GraphFKEdge V E M → Bool) :
      fkBondWeight (graphFKCoupling M J g) a = bernoulliProductMass (graphMeshTrotterOpen M J g) a := by
    unfold bernoulliProductMass fkBondWeight
    apply Finset.prod_congr rfl
    intro e _
    cases a e <;> simp [graphMeshTrotterOpen,bernoulliBitMass]
  unfold fkPinnedEventProbability meshCountTiltedMean
  simp_rw [fkPinnedBondWeight_plus_eq_unpinned_count,he,hB,graphMeshUnpinnedClusters]
  congr 1
  · apply Finset.sum_congr (by ext; simp)
    intro a _
    split <;> simp_all [mul_comm]
  · apply Finset.sum_congr (by ext; simp)
    intro a _
    ring

/-- The actual all-plus column-pinned FK failure probability converges
to its normalized continuum counterpart for the side-cut strip event.
This is a fixed-domain statement only. -/
theorem graphPinnedMesh_noCross_tendsto_circle (src dst : E → V)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g)
    (lo hi : Finset V) (H : E → Bool) (A B : V → Prop)
    (r : ℝ≥0) (p : E ⊕ V → ℝ≥0) (hp : ∑ i, p i = 1)
    (hS : ∀ e : E, (r:ℝ)*(p (.inl e):ℝ) = 2*J e)
    (hT : ∀ x : V, (r:ℝ)*(p (.inr x):ℝ) = g)
    (Q : Finset ℝ) (hQ : ∀ q ∈ Q, q ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun M : ℕ =>
      fkPinnedEventProbability (graphFKSrc src) (graphFKDst dst) (graphPinColumns M lo)
        (graphPinColumns M hi) (graphFKCoupling M J g)
        (fun a => ¬meshMaskedColumnCross src dst H A B a)) atTop
      (𝓝 (commonPoissonFKMean (markedPoissonCircleLaw r p) (circleGraphUnpinnedClusters src dst (↑lo ∪ ↑hi) Q)
        (fun w => if ¬circleMaskedColumnCross src dst H A B Q w then 1 else 0))) := by
  let Ω := PoissonIIDMarks ((E ⊕ V) × ℝ)
  let μ := markedPoissonCircleLaw r p
  let _ : IsProbabilityMeasure μ := markedPoissonCircle_isProbabilityMeasure r p hp
  let N : Ω → ℕ := fun w => w.1
  let P := (↑lo ∪ ↑hi : Set V)
  let K := fun (M : ℕ) => graphMeshUnpinnedClusters M src dst P
  let U (M : ℕ) (a : GraphFKEdge V E M → Bool) : ℝ :=
    if ¬meshMaskedColumnCross src dst H A B a then 1 else 0
  let k (M : ℕ) (w : Ω) := K M (graphPoissonSampleOpen w.2 M)
  let kC := circleGraphUnpinnedClusters src dst P Q
  let kInf := stabilizedNat k
  let f (M : ℕ) (w : Ω) := U M (graphPoissonSampleOpen w.2 M)
  let fInf (w : Ω) : ℝ := if ¬circleMaskedColumnCross src dst H A B Q w then 1 else 0
  have hk (M : ℕ) : Measurable (k M) := measurable_meshObservable M (K M)
  have hf (M : ℕ) : Measurable (f M) := measurable_meshObservable M (U M)
  have hK (M : ℕ) (a : GraphFKEdge V E M → Bool) : K M a ≤ graphMeshClusters M src dst a :=
    graphMeshUnpinnedClusters_le M src dst P a
  have hB (M : ℕ) (w : Ω) : k M w ≤ Fintype.card V+N w :=
    (hK _ _).trans (graphPoissonSample_cluster_bound M src dst w.2)
  have hU (M : ℕ) (a : GraphFKEdge V E M → Bool) : |U M a| ≤ 1 := by
    unfold U
    split <;> norm_num
  have hCnt := graphMeshUnpinnedClusters_eventually src dst P r p hp Q hQ
  have hObs := graphPoissonSample_strip_eventually src dst H A B r p hp Q hQ
  have hKC : kInf =ᵐ[μ] kC := by
    filter_upwards [hCnt] with w hw
    exact stabilizedNat_eq k w (kC w) hw
  have hStab : ∀ᵐ w ∂μ, ∀ᶠ M in atTop, k M w = kInf w ∧ f M w = fInf w := by
    filter_upwards [hKC,hCnt,hObs] with w he hw hv
    filter_upwards [hw,hv] with M hCntM hObsM
    refine ⟨hCntM.trans he.symm,?_⟩
    dsimp only [f,U,fInf]
    rw [hObsM]
  have hBInf : ∀ᵐ w ∂μ, kInf w ≤ Fintype.card V+N w := by
    filter_upwards [hStab] with w hw
    obtain ⟨M,hM,_⟩ := hw.exists
    exact hM ▸ hB M w
  have hDCT := tendsto_commonPoissonFKMean μ r N (markedPoissonCircle_total_hasLaw r p hp)
    (Fintype.card V) k kInf f fInf hk (measurable_stabilizedNat k hk) hf
    (fun M => ae_of_all _ (hB M)) hBInf (fun M => ae_of_all _ fun _ => hU _ _)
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
  let X (M : ℕ) := meshCountTiltedMean M (graphMeshTrotterOpen M J g) (K M) (U M)
  let Y (M : ℕ) := meshCountTiltedMean M (graphMeshPoissonOpen M J g) (K M) (U M)
  have hDiff : Tendsto (fun M => X M-Y M) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (graphMesh_countTilted_comparison src dst J hJ g hg K hK U hU)
  have hGrid (M : ℕ) : commonPoissonFKMean μ (k M) (f M) = Y M := by
    unfold commonPoissonFKMean Y meshCountTiltedMean
    change ((∫ w : Ω, (2:ℝ)^K M (graphPoissonSampleOpen w.2 M) *
      U M (graphPoissonSampleOpen w.2 M) ∂μ) /
        (∫ w : Ω, (2:ℝ)^K M (graphPoissonSampleOpen w.2 M) ∂μ)) = _
    rw [graphPoissonSampleOpen_integral M J g r p hp hS hT (fun a => (2:ℝ)^K M a * U M a),
      graphPoissonSampleOpen_integral M J g r p hp hS hT (fun a => (2:ℝ)^K M a)]
  have hYlim : Tendsto Y atTop (𝓝 (commonPoissonFKMean μ kC fInf)) := hDCT.congr hGrid
  have hXlim : Tendsto X atTop (𝓝 (commonPoissonFKMean μ kC fInf)) := by
    simpa [Pi.add_def] using hDiff.add hYlim
  apply hXlim.congr
  intro M
  have hU' : U M = fun a => @ite ℝ (¬meshMaskedColumnCross src dst H A B a)
      (Classical.propDecidable _) 1 0 := by
    funext a
    by_cases h : meshMaskedColumnCross src dst H A B a <;> simp [U,h]
  dsimp only [X,K,P]
  rw [hU']
  exact (graphMeshPinnedProbability_eq_countTilt M src dst lo hi J g
    (fun a => ¬meshMaskedColumnCross src dst H A B a)).symm

section Rectangle
variable (n h : ℕ)
variable [MeasurableSpace (RectPinEdge n h ⊕ RectPinVertex n h)]
variable [MeasurableSingletonClass (RectPinEdge n h ⊕ RectPinVertex n h)]

/-- Literal continuum rectangular failure probability after cutting
lateral links. Both plus pin rows and all other intended pin columns
are retained in the cluster fugacity; none is used in the path event. -/
def rectPoissonCutNoCross (a b : ℕ) (k g : ℝ) (hk : 0 ≤ k) (hg : 0 ≤ g) : ℝ :=
  commonPoissonFKMean (graphPoissonPhysicalLaw (rectCutCouplings n h k) (rectCutCouplings_nonneg n h hk) g hg)
    (circleGraphUnpinnedClusters rectPinSrc rectPinDst
      ((↑(rectPinBottom n h) ∪ ↑(rectPinPositive n h)) : Set (RectPinVertex n h)) ∅)
    (fun w => if ¬circleMaskedColumnCross rectPinSrc rectPinDst (rectPoissonStripMask a b)
        (rectStripTerminals a) (rectStripTerminals b) ∅ w then 1 else 0)

theorem rectCutNoCross_tendsto_physical (a b : ℕ) (hab : a ≤ b) (k g : ℝ)
    (hk : 0 ≤ k) (hg : 0 < g) :
    Tendsto (fun M : ℕ => rectCutNoCrossProbability n h M a b k g) atTop
      (𝓝 (rectPoissonCutNoCross n h a b k g hk hg.le)) := by
  let V := RectPinVertex n h
  let E := RectPinEdge n h
  let J := rectCutCouplings n h k
  let hJ := rectCutCouplings_nonneg n h hk
  let R := graphPoissonTotalIntensity (V := V) J hJ g hg.le
  let P (c : E ⊕ V) := graphPoissonMarkIntensity J hJ g hg.le c / R
  have hR : 0 < R := by
    let x : V := .inl (0,0)
    have hx := Finset.single_le_sum (s := (Finset.univ : Finset (E ⊕ V)))
      (f := graphPoissonMarkIntensity J hJ g hg.le) (fun _ _ => zero_le)
      (Finset.mem_univ (.inr x))
    exact (show 0 < (⟨g,hg.le⟩ : ℝ≥0) from hg).trans_le hx
  have hP : ∑ i, P i = 1 := by
    simp only [P,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hR.ne'
  have he (c : E ⊕ V) : R*P c = graphPoissonMarkIntensity J hJ g hg.le c := by
    simp [P,mul_div_assoc',mul_comm,mul_div_cancel_right₀ _ hR.ne']
  have hS (e : E) : (R:ℝ)*(P (.inl e):ℝ) = 2*J e := by
    rw [← NNReal.coe_mul,he]
    rfl
  have hT (x : V) : (R:ℝ)*(P (.inr x):ℝ) = g := by
    rw [← NNReal.coe_mul,he]
    rfl
  apply (graphPinnedMesh_noCross_tendsto_circle rectPinSrc rectPinDst J hJ g hg
    (rectPinBottom n h) (rectPinPositive n h) (rectPoissonStripMask a b)
    (rectStripTerminals a) (rectStripTerminals b) R P hP hS hT ∅ (by simp)).congr
  intro M
  unfold rectCutNoCrossProbability
  congr 1
  funext s
  exact propext (rectIntrinsicCross_eq_masked hab s).symm.not

/-- The finite quantum pressure estimate carries to the normalized
actual continuum no-crossing probability. This bound retains its
exact finite-box pinned magnetization assumption and supplies no
infinite-volume, line-field or block-gluing estimate. -/
theorem rectPoissonCutNoCross_le_exp (p q : ℕ) (g : ℝ) (hg : 0 < g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hpq : p < q) (hq : q ≤ h+1)
    (m : ℝ) (hm : 0 < m)
    (hmag : ∀ k ∈ Set.Icc a b, ∀ x (i : ℕ), i ≤ h+1 →
      m < rectPinMean n h k g (rectPinColumn n h x i)) :
    rectPoissonCutNoCross n h p q b g (ha.trans hab) hg.le ≤
      Real.exp (4*|b| * h - 2*((n:ℝ)+1)*m^2*(b-a)) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  exact le_of_tendsto (rectCutNoCross_tendsto_physical n h p q hpq.le b g (ha.trans hab) hg)
    (eventually_rectCutNoCross_le_exp n h p q g hg ha hab hpq hq m hm hmag ε hε)

end Rectangle

end TFIMCKG
