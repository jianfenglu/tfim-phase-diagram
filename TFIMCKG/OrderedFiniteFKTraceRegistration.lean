module
public import TFIMCKG.OrderedInfiniteFKColorCylinders
public import TFIMCKG.OrderedFreeMarkedCylinderMesh
public import TFIMCKG.OrderedPoissonGraphLimit

/-! The free finite trace kernel is exactly the previously verified
finite Edwards–Sokal hit-cluster expression. Pass to the literal
cluster-weighted marked Poisson expectation at each box. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Filter
open scoped Classical BigOperators Topology NNReal

variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]

def orderedFreeFKTrace (s d : E→V) (ω : E→Bool) (x : I→V) : OrderedFKColorTrace I :=
  (fun i j=>decide (fkIntrinsicConnected s d ω (x i) (x j)),fun _=>false)

omit [Fintype E] in
theorem orderedFreeFKTrace_allTrue_eq (s d : E→V) (ω : E→Bool) (x : I→V) (ρ : Measure Bool) :
    orderedFKColorTrace_allTrue ρ (orderedFreeFKTrace s d ω x) =
      orderedFKAllTrueColorProbability s d ω (Set.range x) := by
  let row (i j : I) : Bool := decide (fkIntrinsicConnected s d ω (x i) (x j))
  let cls (i : I) : OrderedFKHitCluster s d ω (Set.range x) :=
    ⟨Quotient.mk (fkClusterSetoid s d ω) (x i),x i,⟨i,rfl⟩,rfl⟩
  have hk (i j : I) : row i=row j ↔ cls i=cls j := by
    constructor
    · intro h
      have hi : fkIntrinsicConnected s d ω (x i) (x i) := Relation.EqvGen.refl _
      have hj : fkIntrinsicConnected s d ω (x j) (x i) := by
        have H := congrFun h i
        simpa [row,hi,eq_comm] using H
      apply Subtype.ext
      exact (Quotient.sound hj).symm
    · intro h
      funext k
      have H (a : I) : row a k=true ↔ cls a=cls k := by
        change decide (fkIntrinsicConnected s d ω (x a) (x k))=true ↔ cls a=cls k
        rw [decide_eq_true_eq]
        exact ⟨fun hc=>Subtype.ext (Quotient.sound hc),fun hc=>Quotient.exact (congrArg Subtype.val hc)⟩
      exact Bool.eq_iff_iff.mpr ((H i).trans ((congrArg (·=cls k) h).to_iff.trans (H j).symm))
  let _ : Finite (OrderedFKHitCluster s d ω (Set.range x)) := by
    unfold OrderedFKHitCluster
    infer_instance
  let _ := Fintype.ofFinite (OrderedFKHitCluster s d ω (Set.range x))
  have hC : (Finset.univ.image cls) = Finset.univ := by
    ext c
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      obtain ⟨z,hz,he⟩ := c.property
      obtain ⟨i,hi⟩ := hz
      refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
      apply Subtype.ext
      change Quotient.mk _ (x i)=c.val
      rw [hi,he]
  have hcard : (Finset.univ.image row).card=Nat.card (OrderedFKHitCluster s d ω (Set.range x)) := by
    rw [orderedFK_card_image_eq_of_kernel Finset.univ row cls (fun i _ j _=>hk i j),hC,Finset.card_univ,
      Nat.card_eq_fintype_card]
  unfold orderedFKColorTrace_allTrue orderedFKAllTrueColorProbability
    orderedFKColorTrace_freeLabels orderedFreeFKTrace
  simp only [Bool.false_eq_true,exists_false,ite_false,mul_one,Finset.filter_true]
  change ((2:ℝ)⁻¹)^(Finset.univ.image row).card=_
  rw [hcard]

variable [Nonempty V] [DecidableEq V]
variable [MeasurableSpace V] [MeasurableSingletonClass V]
variable [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)]

theorem orderedHalfOpenCircleCell_at_meshTime (M : ℕ) (i : Fin (M+1)) :
    halfOpenCircleCell M (orderedWorldlineStepTime M i)=i := by
  have hn : 0<(M:ℝ)+1 := by positivity
  have hi : (i.val:ℝ)<(M:ℝ)+1 := by exact_mod_cast i.isLt
  have hI : orderedWorldlineStepTime M i∈Set.Ico (0:ℝ) 1 := by
    unfold orderedWorldlineStepTime
    exact ⟨by positivity,(div_lt_one hn).2 hi⟩
  rw [halfOpenCircleCell,dite_eq_left hI]
  apply Fin.ext
  change (fkTimeBin (M+1) (orderedWorldlineStepTime M i)).toNat=i.val
  have he : ((M+1:ℕ):ℝ)*orderedWorldlineStepTime M i=(i.val:ℝ) := by
    unfold orderedWorldlineStepTime
    push_cast
    field_simp [hn.ne']
  rw [fkTimeBin,he,Int.floor_natCast]
  simp

/-- The fixed-box free finite rule, with the literal sorted Poisson
graph and its actual cluster weight (not mesh tags in the limit).
A normalized mark-law realization may use this equality directly. -/
theorem orderedFreePhysical_allTrue_eq_markedFKTrace
    (s d : E→V) (g : ℝ≥0) (hg : 0<(g:ℝ)) (K : ℝ) (hK : 0≤K)
    (r : ℝ≥0) (p : E⊕V→ℝ≥0) (hp : ∑ i,p i=1)
    (hS : ∀ e : E,(r:ℝ)*(p (.inl e):ℝ)=2*K)
    (hT : ∀ x : V,(r:ℝ)*(p (.inr x):ℝ)=(g:ℝ))
    (x : I→V) (q : I→OrderedWorldlineRationalTime) (ρ : Measure Bool) :
    (∫w,orderedPhysicalAllTrue (orderedPoissonWorldlinePath w) x q
      ∂orderedFreePhysicalMarkedGibbs s d g K) =
      commonPoissonFKMean (markedPoissonCircleLaw r p)
        (circleGraphMarkedClusters s d (Finset.univ.image fun i=>(q i).val))
        (fun w=>orderedFKColorTrace_allTrue ρ
          (fun i j=>markedCircleQueries s d (Finset.univ.image fun i=>(q i).val) w
            (x i,⟨(q i).val,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
            (x j,⟨(q j).val,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩),fun _=>false)) := by
  let Q : Finset ℝ := Finset.univ.image (fun i=>(q i).val)
  have hQ (u : ℝ) (hu : u∈Q) : u∈Set.Ico (0:ℝ) 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact (orderedRationalFKPoint_real ((0,0),q i)).2.property
  let obs (i : I) : CircleGraphQuery V Q :=
    (x i,⟨(q i).val,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
  let F (a : CircleGraphQuery V Q→CircleGraphQuery V Q→Bool) :=
    orderedFKColorTrace_allTrue ρ (fun i j=>a (obs i) (obs j),fun _=>false)
  have hF (a : CircleGraphQuery V Q→CircleGraphQuery V Q→Bool) : |F a|≤1 := by
    unfold F orderedFKColorTrace_allTrue
    simp only [Bool.false_eq_true,exists_false,ite_false,mul_one]
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨M,j,hM,hq⟩ := orderedFiniteRationalTimes_cofinalMesh q
  have hSpin := orderedFreeMesh_allTrue_tendsto s d g hg K x q M j hM hq
  have hFK := (graphMesh_fk_tendsto_marked_circle s d (fun _=>K) (fun _=>hK)
    (g:ℝ) hg r p hp hS hT Q hQ F hF).comp hM
  apply tendsto_nhds_unique hSpin
  apply hFK.congr
  intro n
  let c := fun i=>(x i,j n i)
  let P : Finset (GraphFKVertex V (M n)) := Finset.univ.image c
  have hP : (P:Set (GraphFKVertex V (M n)))=Set.range c := by
    ext z
    simp [P]
  have he (a : GraphFKVertex V (M n)→Bool) : (∀ i,a (x i,j n i)=true) ↔ ∀ z∈P,a z=true := by
    constructor
    · intro H z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact H i
    · intro H i
      exact H _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  simp_rw [he,orderedIsingNoField_allTrue_eq_FK,hP]
  apply congrArg (fkFreeAverage (graphFKSrc s) (graphFKDst d)
    (graphFKCoupling (M n) (fun _=>K) (g:ℝ)))
  funext a
  have hCell (i : I) : halfOpenCircleCell (M n) ((q i).val:ℝ)=j n i := by
    rw [←hq n i]
    exact orderedHalfOpenCircleCell_at_meshTime (M n) (j n i)
  simpa only [F,meshCircleQueries,obs,hCell,orderedFreeFKTrace] using
    orderedFreeFKTrace_allTrue_eq (graphFKSrc s) (graphFKDst d) a c ρ

end TFIMCKG
