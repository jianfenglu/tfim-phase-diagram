module
public import TFIMCKG.OrderedFKAmbientConnectionGeometry
public import TFIMCKG.OrderedFKAmbientFiniteTestMonotone
public import TFIMCKG.OrderedFKWindowJointLimit
public import TFIMCKG.OrderedFKWindowSqueeze

/-! Positive same-configuration partition bits for finitely many
registered spacetime pairs. The full-space event is the monotone union
of actual finite spatial witnesses; a single box suffices for the
whole finite conjunction. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology

variable {I : Type}

def orderedFKAmbientInsideJoint (R : ℕ) (S : Finset I)
    (p q : I→OrderedContinuumFKPoint) : Set OrderedFKAmbientDyadicCode :=
  {C | ∀ i∈S,C∈orderedFKAmbientInsideConnection R (p i) (q i)}

def orderedFKAmbientReachedJoint (S : Finset I) (p q : I→OrderedContinuumFKPoint) :
    Set OrderedFKAmbientDyadicCode :=
  {C | ∀ i∈S,C∈orderedContinuumFKReached orderedFKAmbientInsideConnection (p i) (q i)}

theorem orderedFKAmbientInsideJoint_measurable (R : ℕ) (S : Finset I) (p q : I→OrderedContinuumFKPoint) :
    MeasurableSet (orderedFKAmbientInsideJoint R S p q) := by
  have h : orderedFKAmbientInsideJoint R S p q =
      ⋂ i : S,orderedFKAmbientInsideConnection R (p i.val) (q i.val) := by
    ext C
    simp [orderedFKAmbientInsideJoint]
  rw [h]
  exact MeasurableSet.iInter (fun i=>orderedFKAmbientInsideConnection_measurable R (p i.val) (q i.val))

theorem orderedFKAmbientInsideJoint_mono_window (S : Finset I) (p q : I→OrderedContinuumFKPoint) :
    Monotone (fun R=>orderedFKAmbientInsideJoint R S p q) := by
  intro r R h C hC i hi
  exact orderedFKAmbientInsideConnection_mono_window (p i) (q i) h (hC i hi)

theorem orderedFKAmbientInsideJoint_increasingCode (R : ℕ) (S : Finset I)
    (p q : I→OrderedContinuumFKPoint) {C D : OrderedFKAmbientDyadicCode} (h : C≤D) :
    C∈orderedFKAmbientInsideJoint R S p q → D∈orderedFKAmbientInsideJoint R S p q := by
  intro hC i hi
  exact orderedFKAmbientInsideConnection_increasingCode R (p i) (q i) h (hC i hi)

theorem orderedFKAmbientReachedJoint_eq_iUnion (S : Finset I) (p q : I→OrderedContinuumFKPoint) :
    orderedFKAmbientReachedJoint S p q=⋃ R,orderedFKAmbientInsideJoint R S p q := by
  ext C
  constructor
  · intro hC
    have hE : ∀ i∈S,∀ᶠ R : ℕ in atTop,C∈orderedFKAmbientInsideConnection R (p i) (q i) := by
      intro i hi
      obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (hC i hi)
      filter_upwards [eventually_ge_atTop r] with R hR
      exact orderedFKAmbientInsideConnection_mono_window (p i) (q i) hR hr
    obtain ⟨R,hR⟩ := ((eventually_all_finset S).2 hE).exists
    exact Set.mem_iUnion.mpr ⟨R,hR⟩
  · intro hC i hi
    obtain ⟨R,hR⟩ := Set.mem_iUnion.mp hC
    exact Set.mem_iUnion.mpr ⟨R,hR i hi⟩

theorem orderedFKAmbientReachedJoint_measurable (S : Finset I) (p q : I→OrderedContinuumFKPoint) :
    MeasurableSet (orderedFKAmbientReachedJoint S p q) := by
  rw [orderedFKAmbientReachedJoint_eq_iUnion]
  exact MeasurableSet.iUnion (fun R=>orderedFKAmbientInsideJoint_measurable R S p q)

def orderedFKWindowPairClockSet (S : Finset I) (p q : I→OrderedContinuumFKPoint) : Finset ℝ :=
  S.image (fun i=>(p i).2.val) ∪ S.image (fun i=>(q i).2.val)

theorem orderedFKWindowPairClockSet_support (S : Finset I) (p q : I→OrderedContinuumFKPoint) :
    ∀ t∈orderedFKWindowPairClockSet S p q,t∈Set.Ico (0:ℝ) 1 := by
  intro t h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (p i).2.property
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (q i).2.property

def orderedFKAmbientWindowPairAtom (R : ℕ) (S : Finset I) (p q : I→OrderedContinuumFKPoint)
    (x y : S→Site (2*R+1)) (i : S) :
    OrderedFKWindowAtom (Site (2*R+1)) (OrderedRectBond (2*R) (2*R))
      (orderedFKWindowPairClockSet S p q) :=
  .pair (x i,⟨(p i.val).2.val,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩)⟩)
    (y i,⟨(q i.val).2.val,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩)⟩)

theorem orderedFKAmbientInsideJoint_eq_windowEvent (R : ℕ) (S : Finset I)
    (p q : I→OrderedContinuumFKPoint) (x y : S→Site (2*R+1))
    (hx : ∀ i : S,orderedCenteredPhysicalSite R (x i)=(p i.val).1)
    (hy : ∀ i : S,orderedCenteredPhysicalSite R (y i)=(q i.val).1) :
    orderedFKAmbientInsideJoint R S p q={C |
      orderedFKWindowJoint_eventual orderedRectBondSrc orderedRectBondDst
        (orderedFKWindowPairClockSet S p q) (Finset.univ : Finset S)
        (orderedFKAmbientWindowPairAtom R S p q x y)
        (orderedFKDyadicRestrict (orderedFKCenteredTag R) C)} := by
  ext C
  have hPair (i : S) :
      C∈orderedFKAmbientInsideConnection R (p i.val) (q i.val) ↔
      ∀ᶠ n : ℕ in atTop,orderedFKWindowAtom_mesh orderedRectBondSrc orderedRectBondDst
        (orderedFKWindowPairClockSet S p q) (orderedFKAmbientWindowPairAtom R S p q x y i)
        (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) n) := by
    rw [orderedFKAmbientInsideConnection_eq_registered R (p i.val) (q i.val)
      (x i) (y i) (hx i) (hy i)]
    simp only [Set.mem_setOf_eq,orderedFKDyadicCodeEventuallyConnected,orderedFKAmbientWindowPairAtom,
      orderedFKWindowAtom_mesh,meshCircleQueries,decide_eq_true_eq]
  constructor
  · intro h
    unfold orderedFKWindowJoint_eventual orderedFKWindowJoint_dyadic orderedFKWindowJoint_mesh
    exact (eventually_all_finset (Finset.univ : Finset S)).2
      (fun i _=>(hPair i).1 (h i.val i.property))
  · intro h i hi
    exact (hPair ⟨i,hi⟩).2
      (((eventually_all_finset (Finset.univ : Finset S)).1 h) ⟨i,hi⟩ (Finset.mem_univ _))

/-- No exchange of growing spatial windows: the upper bound uses
same-window domination, and the lower bound uses convergence at each
fixed comparison window followed by monotone convergence in that
window. Both are needed. -/
theorem orderedFKAmbientInsideJoint_fullBox_squeeze
    (S : Finset I) (p q : I→OrderedContinuumFKPoint)
    (ν : ℕ→Measure OrderedFKAmbientDyadicCode) (μ : Measure OrderedFKAmbientDyadicCode)
    [∀ R,IsProbabilityMeasure (ν R)] [IsProbabilityMeasure μ]
    (hFix : ∀ R,Tendsto (fun U=>(ν U).real (orderedFKAmbientInsideJoint R S p q)) atTop
      (𝓝 (μ.real (orderedFKAmbientInsideJoint R S p q))))
    (hDom : ∀ᶠ R in atTop,(ν R).real (orderedFKAmbientInsideJoint R S p q)≤
      μ.real (orderedFKAmbientInsideJoint R S p q)) :
    Tendsto (fun R=>(ν R).real (orderedFKAmbientInsideJoint R S p q)) atTop
      (𝓝 (μ.real (orderedFKAmbientReachedJoint S p q))) := by
  let D (R : ℕ) := orderedFKAmbientInsideJoint R S p q
  have hμ : Tendsto (fun R=>μ.real (D R)) atTop (𝓝 (μ.real (orderedFKAmbientReachedJoint S p q))) := by
    rw [orderedFKAmbientReachedJoint_eq_iUnion]
    apply (ENNReal.tendsto_toReal_iff (fun _=>measure_ne_top _ _) (measure_ne_top _ _)).mpr
    exact tendsto_measure_iUnion_atTop (μ:=μ) (orderedFKAmbientInsideJoint_mono_window S p q)
  apply orderedFK_window_squeeze hμ hFix hDom
  intro R
  filter_upwards [eventually_ge_atTop R] with U hU
  exact measureReal_mono (orderedFKAmbientInsideJoint_mono_window S p q hU)

end TFIMCKG
