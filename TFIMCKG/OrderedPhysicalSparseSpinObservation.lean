module
public import TFIMCKG.OrderedNativeFromMeasurableVersions

/-! The insertion is exactly the time-zero spin, not its time average.
It is a single rational coordinate and costs no new rod approximation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical NNReal Topology Interval BigOperators

def orderedRationalInsertedSpin {I : Type}
    (includeSpin : Bool) (x : I) (X : OrderedRationalRodArray I) : ℝ :=
  if includeSpin then spin (X (x,orderedWorldlineZeroRational)) else 1

theorem orderedRationalInsertedSpin_abs_le {I : Type}
    (b : Bool) (x : I) (X : OrderedRationalRodArray I) :
    |orderedRationalInsertedSpin b x X|≤1 := by
  unfold orderedRationalInsertedSpin
  cases b <;> cases X (x,orderedWorldlineZeroRational) <;> norm_num [spin]

theorem orderedRationalInsertedSpin_finite {I : Type} (b : Bool) (x : I) :
    OrderedFiniteRationalObservable (orderedRationalInsertedSpin b x) := by
  classical
  let q := (x,orderedWorldlineZeroRational)
  refine ⟨{q},fun Y=>if b then spin (Y ⟨q,Finset.mem_singleton_self q⟩) else 1,?_⟩
  rfl

def orderedAmbientRodApproximation_mul_spin {J : Type} [Fintype J]
    (loc : J→ℤ×ℤ) (F : OrderedGlobalRationalPath→ℝ)
    (A : OrderedAmbientRodApproximation loc F) (b : Bool) (x : ℤ×ℤ) :
    OrderedAmbientRodApproximation loc (fun X=>orderedRationalInsertedSpin b x X*F X) where
  grid M X := orderedRationalInsertedSpin b x X*A.grid M X
  constant := A.constant
  bound := A.bound
  constant_nonneg := A.constant_nonneg
  measurable := (orderedFiniteRationalObservable_measurable
    (orderedRationalInsertedSpin_finite b x)).mul A.measurable
  finite M := orderedFiniteRationalObservable_mul (orderedRationalInsertedSpin_finite b x) (A.finite M)
  physical_bound p hp := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (orderedRationalInsertedSpin_abs_le b x _)).trans
      (A.physical_bound p hp)
  error M p hp := by
    rw [←mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (orderedRationalInsertedSpin_abs_le b x _)).trans
      (A.error M p hp)

variable {V A : Type} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSpace A]

def orderedWorldlineRawTestRiemann_mul (ν : Measure A) (P : A→V→ℝ→Bool)
    (FM GM : (M : ℕ)→SpinConfig (GraphFKVertex V M)→ℝ) (F G : A→ℝ)
    (hF : OrderedWorldlineRawTestRiemann ν P FM F)
    (hG : OrderedWorldlineRawTestRiemann ν P GM G) :
    OrderedWorldlineRawTestRiemann ν P (fun M a=>FM M a*GM M a) (F*G) where
  B := hF.B*hG.B
  B_nonneg := mul_nonneg hF.B_nonneg hG.B_nonneg
  measMesh M := (hF.measMesh M).mul (hG.measMesh M)
  measTest := hF.measTest.mul hG.measTest
  boundMesh M := by
    filter_upwards [hF.boundMesh M,hG.boundMesh M] with w hf hg
    rw [abs_mul]
    exact mul_le_mul hf hg (abs_nonneg _) hF.B_nonneg
  limitTest := by
    filter_upwards [hF.limitTest,hG.limitTest] with w hf hg
    exact hf.mul hg

def orderedMeshSparseSpinInsertion (M : ℕ) (b : Bool) (x : V)
    (k : ℕ) (pos : Fin k→V) (t : ℝ) (a : SpinConfig (GraphFKVertex V M)) : ℝ :=
  (if b then spin (a (x,0)) else 1)*orderedWorldlineMeshSparseTilt M k pos t a

def orderedPoissonSparseSpinInsertion [Nonempty V] [MeasurableSingletonClass V]
    (b : Bool) (x : V) (k : ℕ) (pos : Fin k→V) (t : ℝ)
    (w : OrderedPoissonWorldlineSample V) : ℝ :=
  (if b then spin (orderedPoissonWorldlinePath w x 0) else 1)*orderedPoissonPhysicalSparseTilt k pos t w

def orderedPoissonSparseSpinInsertion_Riemann [Nonempty V] [MeasurableSingletonClass V]
    (ν : Measure (OrderedPoissonWorldlineSample V)) (b : Bool) (x : V)
    (k : ℕ) (pos : Fin k→V) (t : ℝ) :
    OrderedWorldlineRawTestRiemann ν orderedPoissonWorldlinePath
      (fun M=>orderedMeshSparseSpinInsertion M b x k pos t)
      (orderedPoissonSparseSpinInsertion b x k pos t) := by
  let H := orderedPoissonPhysicalSparseRiemann ν k pos t
  cases b
  · have hFM : (fun M=>orderedMeshSparseSpinInsertion M false x k pos t)=
        (fun M=>orderedWorldlineMeshSparseTilt M k pos t) := by
      funext M a
      simp [orderedMeshSparseSpinInsertion]
    have hF : orderedPoissonSparseSpinInsertion false x k pos t =
        orderedPoissonPhysicalSparseTilt k pos t := by
      funext w
      simp [orderedPoissonSparseSpinInsertion]
    rw [hFM,hF]
    exact H
  · exact orderedWorldlineRawTestRiemann_mul ν orderedPoissonWorldlinePath _ _ _ _
      (orderedPoissonPhysicalSpinRiemann ν x) H

end TFIMCKG
