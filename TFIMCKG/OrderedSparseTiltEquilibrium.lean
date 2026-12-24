module
public import TFIMCKG.OrderedSparseTiltCanonical

/-! The sparse tilt assembly. The distinct analytic inputs are finite
ferromagnetic comparison, fixed-box raw moment limits, local convergence
of the un-tilted boxes, and pure phase factorization. No line-response
limit or tilted-box limit is assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators Topology Interval

def OrderedSparseMeshGHS (v g : ℝ) : Prop :=
  ∀ R k : ℕ, ∀ pos : Fin k → ℕ, ∀ t s : ℝ, 0≤t → t≤s →
    ∀ᶠ M : ℕ in atTop,
      0≤orderedCanonicalMeshLineResponse R M v g s ∧
      orderedCanonicalMeshLineResponse R M v g s≤
        orderedLocalGhostMeshMean M orderedRectBondSrc orderedRectBondDst
          (Sum.elim (orderedCanonicalLine R) (criticalExitInner R))
          (fun _ => v) (Sum.elim (orderedSparseCanonicalLineField R k pos t) (fun _ => v))
          g (criticalBoxCenter R) 0 -
        orderedLocalGhostMeshMean M orderedRectBondSrc orderedRectBondDst
          (orderedCanonicalLine R) (fun _ => v) (orderedSparseCanonicalLineField R k pos t)
          g (criticalBoxCenter R) 0

/-- Four un-tilted, locally inserted expectations in actual boxes.
They are obtained from the mesh for any sufficiently large fixed box,
and subsequently converge as the physical box grows. -/
structure OrderedSparseRawBoxMoments (v g t : ℝ) (k : ℕ) (pos : Fin k → ℕ)
    (zp ap zm am : ℝ) where
  pZ : ℕ → ℝ
  pA : ℕ → ℝ
  fZ : ℕ → ℝ
  fA : ℕ → ℝ
  mesh : ∀ᶠ R : ℕ in atTop,
    pZ R ≠ 0 ∧ fZ R ≠ 0 ∧
    Tendsto (fun M => orderedSparseCanonicalRawPlus R k M pos v g t false) atTop (𝓝 (pZ R)) ∧
    Tendsto (fun M => orderedSparseCanonicalRawPlus R k M pos v g t true) atTop (𝓝 (pA R)) ∧
    Tendsto (fun M => orderedSparseCanonicalRawFree R k M pos v g t false) atTop (𝓝 (fZ R)) ∧
    Tendsto (fun M => orderedSparseCanonicalRawFree R k M pos v g t true) atTop (𝓝 (fA R))
  plusZ : Tendsto pZ atTop (𝓝 zp)
  plusA : Tendsto pA atTop (𝓝 ap)
  freeZ : Tendsto fZ atTop (𝓝 ((zp+zm)/2))
  freeA : Tendsto fA atTop (𝓝 ((ap+am)/2))

theorem orderedSparseRawBoxMoments_quantum_ratios {v g t : ℝ} {k : ℕ} {pos : Fin k → ℕ}
    {zp ap zm am : ℝ} (B : OrderedSparseRawBoxMoments v g t k pos zp ap zm am) (hg : 0<g) :
    ∀ᶠ R : ℕ in atTop,
      orderedSparseCanonicalQuantumPlus R k pos v g t = B.pA R/B.pZ R ∧
      orderedSparseCanonicalQuantumFree R k pos v g t = B.fA R/B.fZ R := by
  filter_upwards [B.mesh] with R h
  obtain ⟨hzp,hzf,hpZ,hpA,hfZ,hfA⟩ := h
  exact orderedSparseCanonicalQuantum_eq_of_raw R k pos v g t hg _ _ _ _ _ _ _ _ hzp hzf
    hpZ hpA hfZ hfA (Eventually.of_forall fun M => orderedSparseCanonicalRawPlus_ratio R k M pos v g t)
    (Eventually.of_forall fun M => orderedSparseCanonicalRawFree_ratio R k M pos v g t)

section PurePhase
variable {Ω : Type*} [MeasurableSpace Ω]
variable (μp μm : Measure Ω) [IsProbabilityMeasure μp] [IsProbabilityMeasure μm]
variable (z : ℕ → Ω → ℝ) (X : Ω → ℝ) (pos : (k : ℕ) → ℕ → Fin k → ℕ)

abbrev orderedSparseW (t : ℝ) (k l : ℕ) :=
  orderedSparseColumnTilt z t k (pos k l)

theorem orderedCanonicalLineResponse_of_sparse_phases
    (v g a s : ℝ) (hg : 0<g) (ha : 0<a) (hs : 0<s)
    (hz : ∀ i, Measurable (z i)) (hzb : ∀ i ω, |z i ω|≤1)
    (hX : Measurable X) (hXb : ∀ ω, |X ω|≤1)
    (hmp : (∫ ω, z 0 ω ∂μp)=a) (hmm : (∫ ω, z 0 ω ∂μm)=-a)
    (hGHS : OrderedSparseMeshGHS v g)
    (hFactor : ∀ t ∈ Set.Ioc 0 s, ∀ k, ∀ μ ∈ ({μp, μm} : Set (Measure Ω)),
      Tendsto (fun l => ∫ ω, orderedSparseW z pos t k l ω ∂μ) atTop
        (𝓝 ((∫ ω, Real.exp (t*z 0 ω) ∂μ)^k)))
    (hBox : ∀ t ∈ Set.Ioc 0 s, ∀ k l,
      Nonempty (OrderedSparseRawBoxMoments v g t k (pos k l)
        (∫ ω, orderedSparseW z pos t k l ω ∂μp)
        (∫ ω, X ω*orderedSparseW z pos t k l ω ∂μp)
        (∫ ω, orderedSparseW z pos t k l ω ∂μm)
        (∫ ω, X ω*orderedSparseW z pos t k l ω ∂μm))) :
    Tendsto (fun R => orderedCanonicalLineResponse R v g s) atTop (𝓝 0) := by
  obtain ⟨t,ht,hw,hw'⟩ := exists_ordered_tilt_separates_pure_measures μp μm (z 0) (hz 0)
    (ae_of_all _ (hzb 0)) (ae_of_all _ (hzb 0)) ha hs hmp hmm
  let B (k l : ℕ) := Classical.choice (hBox t ht k l)
  have hComp (R k l : ℕ) := orderedSparseCanonicalQuantum_compare_of_mesh R k (pos k l)
    v g t s hg (hGHS R k (pos k l) t s ht.1.le ht.2)
  apply tendsto_orderedLineResponse_of_untilted_phase_moments _ (fun R => (hComp R 0 0).1)
    _ _ hw hw'
    (fun k l => ∫ ω, orderedSparseW z pos t k l ω ∂μp)
    (fun k l => ∫ ω, orderedSparseW z pos t k l ω ∂μm)
    (fun k l => ∫ ω, X ω*orderedSparseW z pos t k l ω ∂μp)
    (fun k l => ∫ ω, X ω*orderedSparseW z pos t k l ω ∂μm)
    (fun k l => orderedSparseColumnTilt_moments μp z hz hzb X hX hXb t k (pos k l))
    (fun k l => orderedSparseColumnTilt_moments μm z hz hzb X hX hXb t k (pos k l))
    (fun k => hFactor t ht k μp (by simp)) (fun k => hFactor t ht k μm (by simp))
    (fun k l => (B k l).pZ) (fun k l => (B k l).fZ)
    (fun k l => (B k l).pA) (fun k l => (B k l).fA)
    (fun k l => (B k l).plusZ) (fun k l => (B k l).plusA)
    (fun k l => (B k l).freeZ) (fun k l => (B k l).freeA)
  intro k l
  filter_upwards [orderedSparseRawBoxMoments_quantum_ratios (B k l) hg] with R hR
  simpa only [hR.1,hR.2] using (hComp R k l).2

end PurePhase
end TFIMCKG
