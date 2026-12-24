module
public import TFIMCKG.OrderedSparseTiltEquilibrium
public import TFIMCKG.OrderedSparsePhaseSelection

/-! Distant one-site clustering supplies the common sparse tilt as in
the natural-language DLR proof, without assuming any multipoint
factorization or regular spacing of the chosen sites. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

def OrderedPureOneColumnClustering (μ : Measure Ω) (z : ℕ→Ω→ℝ) (t : ℝ) : Prop :=
  ∀ k (P : Fin k → ℕ), Tendsto
    (fun j => ∫ω, orderedSparseColumnTilt z t k P ω * Real.exp (t*z j ω) ∂μ)
    atTop (𝓝 ((∫ω, orderedSparseColumnTilt z t k P ω ∂μ) *
      (∫ω, Real.exp (t*z 0 ω) ∂μ)))

theorem orderedCanonicalLineResponse_of_one_column_clustering
    (μp μm : Measure Ω) [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
    (z : ℕ→Ω→ℝ) (X : Ω→ℝ)
    (v g a s : ℝ) (hg : 0<g) (ha : 0<a) (hs : 0<s)
    (hz : ∀ i, Measurable (z i)) (hzb : ∀ i ω, |z i ω|≤1)
    (hX : Measurable X) (hXb : ∀ ω, |X ω|≤1)
    (hmp : (∫ ω, z 0 ω ∂μp)=a) (hmm : (∫ ω, z 0 ω ∂μm)=-a)
    (hGHS : OrderedSparseMeshGHS v g)
    (hClus : ∀ t ∈ Set.Ioc 0 s,
      OrderedPureOneColumnClustering μp z t ∧ OrderedPureOneColumnClustering μm z t)
    (hBox : ∀ t ∈ Set.Ioc 0 s, ∀ k (P : Fin k → ℕ), Function.Injective P →
      Nonempty (OrderedSparseRawBoxMoments v g t k P
        (∫ ω, orderedSparseColumnTilt z t k P ω ∂μp)
        (∫ ω, X ω*orderedSparseColumnTilt z t k P ω ∂μp)
        (∫ ω, orderedSparseColumnTilt z t k P ω ∂μm)
        (∫ ω, X ω*orderedSparseColumnTilt z t k P ω ∂μm))) :
    Tendsto (fun R => orderedCanonicalLineResponse R v g s) atTop (𝓝 0) := by
  obtain ⟨t,ht,hw,hw'⟩ := exists_ordered_tilt_separates_pure_measures μp μm (z 0) (hz 0)
    (ae_of_all _ (hzb 0)) (ae_of_all _ (hzb 0)) ha hs hmp hmm
  let A (k : ℕ) (P : Fin k → ℕ) := ∫ ω, orderedSparseColumnTilt z t k P ω ∂μp
  let B (k : ℕ) (P : Fin k → ℕ) := ∫ ω, orderedSparseColumnTilt z t k P ω ∂μm
  let wₚ := ∫ω, Real.exp (t*z 0 ω) ∂μp
  let wₘ := ∫ω, Real.exp (t*z 0 ω) ∂μm
  have hA (k : ℕ) (P : Fin k → ℕ) :
      Tendsto (fun j => A (k+1) (orderedAppendColumn P j)) atTop (𝓝 (A k P*wₚ)) := by
    simpa only [A,wₚ,orderedSparseColumnTilt_append] using (hClus t ht).1 k P
  have hB (k : ℕ) (P : Fin k → ℕ) :
      Tendsto (fun j => B (k+1) (orderedAppendColumn P j)) atTop (𝓝 (B k P*wₘ)) := by
    simpa only [B,wₘ,orderedSparseColumnTilt_append] using (hClus t ht).2 k P
  obtain ⟨pos,hPos,hAp,hAm⟩ := orderedSparse_choose_common_sequence A B wₚ wₘ
    (fun P => by simp [A,orderedSparseColumnTilt]) (fun P => by simp [B,orderedSparseColumnTilt]) hA hB
  let L (k l : ℕ) := Classical.choice (hBox t ht k (pos k l) (hPos k l).1)
  have hComp (R k l : ℕ) := orderedSparseCanonicalQuantum_compare_of_mesh R k (pos k l)
    v g t s hg (hGHS R k (pos k l) t s ht.1.le ht.2)
  apply tendsto_orderedLineResponse_of_untilted_phase_moments _ (fun R => (hComp R 0 0).1)
    wₚ wₘ hw hw'
    (fun k l => A k (pos k l)) (fun k l => B k (pos k l))
    (fun k l => ∫ ω, X ω*orderedSparseColumnTilt z t k (pos k l) ω ∂μp)
    (fun k l => ∫ ω, X ω*orderedSparseColumnTilt z t k (pos k l) ω ∂μm)
    (fun k l => orderedSparseColumnTilt_moments μp z hz hzb X hX hXb t k (pos k l))
    (fun k l => orderedSparseColumnTilt_moments μm z hz hzb X hX hXb t k (pos k l))
    hAp hAm
    (fun k l => (L k l).pZ) (fun k l => (L k l).fZ)
    (fun k l => (L k l).pA) (fun k l => (L k l).fA)
    (fun k l => (L k l).plusZ) (fun k l => (L k l).plusA)
    (fun k l => (L k l).freeZ) (fun k l => (L k l).freeA)
  intro k l
  filter_upwards [orderedSparseRawBoxMoments_quantum_ratios (L k l) hg] with R hR
  simpa only [hR.1,hR.2] using (hComp R k l).2

end TFIMCKG
