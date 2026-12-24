module
public import TFIMCKG.OrderedFKFiniteWiredPhysicalMarkLaw

/-! Literal pinned counterpart of the free stable-path limit. Allows
arbitrary finite local dyadic mark tests, not merely FK connections. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology NNReal BigOperators

variable {V E : Type} [Fintype V] [Fintype E] [MeasurableSpace (E⊕V)]
variable [MeasurableSingletonClass (E⊕V)]

theorem orderedFKWired_tendsto_stable_path
    (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e) (g : ℝ) (hg : 0<g)
    (P : Set V) (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ i,p i=1)
    (hS : ∀ e : E,(r:ℝ)*(p (.inl e):ℝ)=2*J e)
    (hT : ∀ x : V,(r:ℝ)*(p (.inr x):ℝ)=g)
    (F : (M : ℕ)→(GraphFKEdge V E M→Bool)→ℝ)
    (Flim : PoissonIIDMarks ((E⊕V)×ℝ)→ℝ) (hF : ∀ M a,|F M a|≤1)
    (hStable : ∀ᵐ w ∂markedPoissonCircleLaw r p,∀ᶠ M in atTop,
      F M (graphPoissonSampleOpen w.2 M)=Flim w) :
    Tendsto (fun M : ℕ=>meshCountTiltedMean M (graphMeshTrotterOpen M J g)
        (graphMeshUnpinnedClusters M s d P) (F M)) atTop
      (𝓝 (commonPoissonFKMean (markedPoissonCircleLaw r p) (circleGraphUnpinnedClusters s d P ∅) Flim)) := by
  let Ω := PoissonIIDMarks ((E⊕V)×ℝ)
  let μ := markedPoissonCircleLaw r p
  let _ : IsProbabilityMeasure μ := markedPoissonCircle_isProbabilityMeasure r p hp
  let N : Ω→ℕ := fun w=>w.1
  let K (M : ℕ) := graphMeshUnpinnedClusters M s d P
  let U := F
  let k (M : ℕ) (w : Ω) := K M (graphPoissonSampleOpen w.2 M)
  let kC := circleGraphUnpinnedClusters s d P ∅
  let kInf := orderedWiredFKMeasurableClusterCount s d P
  let f (M : ℕ) (w : Ω) := U M (graphPoissonSampleOpen w.2 M)
  let fInf := Flim
  have hk (M : ℕ) : Measurable (k M) := orderedFK_markedMeshObservable_measurable M (K M)
  have hf (M : ℕ) : Measurable (f M) := orderedFK_markedMeshObservable_measurable M (U M)
  have hK (M : ℕ) (a : GraphFKEdge V E M→Bool) : K M a≤graphMeshClusters M s d a :=
    graphMeshUnpinnedClusters_le M s d P a
  have hB (M : ℕ) (w : Ω) : k M w≤Fintype.card V+N w :=
    (hK _ _).trans (graphPoissonSample_cluster_bound M s d w.2)
  have hCnt := graphMeshUnpinnedClusters_eventually s d P r p hp ∅ (by simp)
  have hKC : kInf=ᵐ[μ]kC := orderedWiredFKMeasurableClusterCount_eq_circle_ae s d P r p hp ∅ (by simp)
  have hStab : ∀ᵐ w ∂μ,∀ᶠ M in atTop,k M w=kInf w ∧ f M w=fInf w := by
    filter_upwards [hKC,hCnt,hStable] with w he hw hv
    filter_upwards [hw,hv] with M hCntM hObsM
    exact ⟨hCntM.trans he.symm,hObsM⟩
  have hBInf : ∀ᵐ w ∂μ,kInf w≤Fintype.card V+N w :=
    ae_of_all _ (orderedWiredFKMeasurableClusterCount_bound s d P)
  have hDCT := tendsto_commonPoissonFKMean μ r N (markedPoissonCircle_total_hasLaw r p hp)
    (Fintype.card V) k kInf f fInf hk (orderedWiredFKMeasurableClusterCount_measurable s d P) hf
    (fun M=>ae_of_all _ (hB M)) hBInf (fun M=>ae_of_all _ (fun _=>hF M _)) hStab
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
      (graphMesh_countTilted_comparison s d J hJ g hg K hK U hF)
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
