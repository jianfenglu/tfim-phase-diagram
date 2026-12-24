module
public import TFIMCKG.OrderedRectActualSignedDLR
public import TFIMCKG.OrderedPhysicalSparseDLRBridge

/-! The two pure sparse DLR envelopes follow with the correct signs
from their ordinary signed conditional kernels. The pure-state
thermodynamic convergence of the finite plus/minus test value is
separate from this comparison, and no clustering is assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical BigOperators NNReal Topology Interval

variable {Ω : Type} [m₀ : MeasurableSpace Ω]

def orderedSparsePhysicalColumn (path : Ω→(ℤ×ℤ)→ℝ→Bool) (j : ℕ) (w : Ω) : ℝ :=
  ∫t in (0:ℝ)..1, spin (path w ((j:ℤ),0) t)

def orderedSparseBoxPosition (R j : ℕ) : Site (2*R+1) :=
  (⟨min (R+j) (2*R),by have h := min_le_right (R+j) (2*R); omega⟩,(criticalBoxCenter R).2)

def orderedSparseCenteredExterior (R : ℕ) (e : CriticalSquareExit R) : ℤ×ℤ :=
  let z := (e.2.val:ℤ)-(R:ℤ)
  let l := -(R:ℤ)-1
  let r := (R:ℤ)+1
  if e.1.val=0 then (l,z) else if e.1.val=1 then (r,z) else if e.1.val=2 then (z,l) else (z,r)

def orderedSparseSignedBoxMoment (v : ℝ) (g : ℝ≥0) (t : ℝ) (k : ℕ)
    (P : Fin k→ℕ) (upper : Bool) (R : ℕ) : ℝ :=
  orderedConstantSparseQuantumMoment orderedRectBondSrc orderedRectBondDst (criticalExitInner R)
    v (g:ℝ) t k (orderedSparseBoxPosition R ∘ P) (criticalBoxCenter R) upper

/-- Actual nearest-neighbor conditional density for named sparse
tests. The registered test is an increasing exponential of the *sum*
of literal full time-integrated columns, with distinct labels even
when the requested sites repeat. -/
structure OrderedSparseActualSignedDLRSpec
    (μ : Measure Ω) (path : Ω→(ℤ×ℤ)→ℝ→Bool) (v : ℝ) (g : ℝ≥0) where
  outside : ℕ→MeasurableSpace Ω
  sub : ∀ R,outside R≤m₀
  remote : ∀ R,∀ᶠ j in atTop,@Measurable Ω ℝ (outside R) _ (orderedSparsePhysicalColumn path j)
  stationary : ∀ j,Measure.map (orderedSparsePhysicalColumn path j) μ =
    Measure.map (orderedSparsePhysicalColumn path 0) μ
  supported : orderedPhysicalWorldlineSupport μ path
  signed : ∀ t∈Set.Ioc 0 v,∀ k (P : Fin k→ℕ),∀ᶠ R in atTop,
    OrderedNearestNeighborWorldlineDLR (m₀:=m₀) μ (outside R)
      (orderedUniformPoissonWorldline (Site (2*R+1)) g) orderedPoissonWorldlinePath
      orderedRectBondSrc orderedRectBondDst (criticalExitInner R) v
      (fun w e s=>path w (orderedSparseCenteredExterior R e) s)
      (orderedSparseColumnTilt (orderedSparsePhysicalColumn path) t k P)
      (orderedPoissonPhysicalSparseTilt k (orderedSparseBoxPosition R ∘ P) t)

/-- Both finite constants for the same test and same DLR identity. -/
theorem orderedSparseActualSigned_two_bounds
    (μ : Measure Ω) (path : Ω→(ℤ×ℤ)→ℝ→Bool) (v : ℝ) (hv : 0≤v)
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (D : OrderedSparseActualSignedDLRSpec μ path v g)
    (t : ℝ) (ht : t∈Set.Ioc 0 v) (k : ℕ) (P : Fin k→ℕ) :
    ∀ᶠ R in atTop,∀ᵐ w ∂μ,
      orderedSparseSignedBoxMoment v g t k P false R≤MeasureTheory.condExp (m₀:=m₀)
        (D.outside R) μ (orderedSparseColumnTilt (orderedSparsePhysicalColumn path) t k P) w ∧
      MeasureTheory.condExp (m₀:=m₀) (D.outside R) μ
        (orderedSparseColumnTilt (orderedSparsePhysicalColumn path) t k P) w≤
        orderedSparseSignedBoxMoment v g t k P true R := by
  filter_upwards [D.signed t ht k P] with R hD
  let A := Site (2*R+1)
  let pos := orderedSparseBoxPosition R ∘ P
  let Ext := fun w e s=>path w (orderedSparseCenteredExterior R e) s
  let r := orderedUniformPoissonRate A g
  let p := orderedUniformPoissonTag A
  have hE : ∀ᵐ w ∂μ,∀ e,OrderedFiniteJump (fun s=>spin (Ext w e s)) :=
    eventually_all.mpr (fun e=>D.supported (orderedSparseCenteredExterior R e))
  have h := orderedActualPoissonSigned_envelopes (m₀:=m₀) μ (D.outside R) g hg
    orderedRectBondSrc orderedRectBondDst (criticalExitInner R) v hv Ext _
    (fun M=>orderedWorldlineMeshSparseTilt M k pos t) _
    (orderedPoissonPhysicalSparseRiemann _ k pos t)
    (fun M=>orderedWorldlineMeshSparseTilt_monotone M k pos t ht.1.le) hE hD
  have hBound (b : Bool) := orderedPoisson_constKernel_sparseMoment r p
    (orderedUniformPoissonTag_sum A) g (orderedUniformPoissonRate_tag A g) hg
    orderedRectBondSrc orderedRectBondDst (criticalExitInner R) v t k pos (criticalBoxCenter R) b
  filter_upwards [h] with w hw
  exact ⟨(hBound false).symm.trans_le hw.1,hw.2.trans_eq (hBound true)⟩

/-- No one-sided comparison is an input. Local convergence of the
pure finite box is assumed for the same fixed physical tilt, not a
preexisting envelope or a spatial clustering theorem. -/
def orderedSparsePhysicalDLR_of_actualSigned
    (μ : Measure Ω) (path : Ω→(ℤ×ℤ)→ℝ→Bool) (v : ℝ) (hv : 0≤v)
    (g : ℝ≥0) (hg : 0<(g:ℝ)) (upper : Bool) (D : OrderedSparseActualSignedDLRSpec μ path v g)
    (hPure : ∀ t∈Set.Ioc 0 v,∀ k (P : Fin k→ℕ),
      Tendsto (orderedSparseSignedBoxMoment v g t k P upper) atTop
        (𝓝 (∫w,orderedSparseColumnTilt (orderedSparsePhysicalColumn path) t k P w ∂μ))) :
    OrderedSparsePhysicalDLR μ (orderedSparsePhysicalColumn path) v upper where
  outside := D.outside
  sub := D.sub
  remote := D.remote
  columnStationary := D.stationary
  envelope := by
    intro t ht k P
    let F := orderedSparseColumnTilt (orderedSparsePhysicalColumn path) t k P
    have h := orderedSparseActualSigned_two_bounds μ path v hv g hg D t ht k P
    cases upper
    · refine ⟨fun R=>-orderedSparseSignedBoxMoment v g t k P false R,?_,?_⟩
      · simpa only [orderedSparseSignedTest,Bool.false_eq_true,ite_false,← integral_neg,
          Pi.neg_apply,F] using (hPure t ht k P).neg
      · filter_upwards [h] with R hb
        have hneg := MeasureTheory.condExp_neg (μ:=μ) F (D.outside R)
        filter_upwards [hb,hneg] with w hw hn
        change MeasureTheory.condExp (m₀:=m₀) (D.outside R) μ (-F) w ≤ _
        rw [hn,Pi.neg_apply]
        exact neg_le_neg hw.1
    · refine ⟨orderedSparseSignedBoxMoment v g t k P true,hPure t ht k P,?_⟩
      filter_upwards [h] with R hb
      filter_upwards [hb] with w hw
      exact hw.2

end TFIMCKG
