module
public import TFIMCKG.OrderedFKAmbientCylinderAssociation
public import TFIMCKG.OrderedFKAmbientRationalRod

/-! Association for true unbounded connection events of the native
free continuum code, by a countable real-to-rational witness and
monotone cylinder closures. No uniqueness/percolation is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical Topology

theorem orderedFKAmbientDyadicConnection_increasingCylinder (R n : ℕ)
    (x y : Site (2*R+1)) (t u : ℝ) :
    OrderedIncreasingCylinder {C : OrderedFKAmbientDyadicCode |
      fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) n)
        (x,halfOpenCircleCell (orderedFKDyadicMeshSize n) t)
        (y,halfOpenCircleCell (orderedFKDyadicMeshSize n) u)} := by
  let M := orderedFKDyadicMeshSize n
  let E := GraphFKEdge (Site (2*R+1)) (OrderedRectBond (2*R) (2*R)) M
  let Q : E→OrderedFKDyadicIndex OrderedFKAmbientTag :=
    fun e=> match e with
      | .inl (z,k)=> (orderedFKCenteredTag R (.inl z),n,k.val)
      | .inr (z,k)=> (orderedFKCenteredTag R (.inr z),n,k.val)
  let S := Finset.univ.image Q
  let q (e : E) : S := ⟨Q e,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩⟩
  let s := graphFKSrc (M:=M) (@orderedRectBondSrc (2*R) (2*R))
  let d := graphFKDst (M:=M) (@orderedRectBondDst (2*R) (2*R))
  let B : Set (S→Bool) := {a | fkIntrinsicConnected s d (a∘q)
    (x,halfOpenCircleCell M t) (y,halfOpenCircleCell M u)}
  have hB : IsUpperSet B := by
    intro a b hab ha
    exact fkIntrinsicConnected_mono (src:=s) (dst:=d) (fun e=>hab (q e)) ha
  refine ⟨S,B,hB,?_⟩
  ext C
  change fkIntrinsicConnected s d _ _ _ ↔ fkIntrinsicConnected s d (S.restrict C∘q) _ _
  have hF : orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) n =
      S.restrict C∘q := by
    funext e
    cases e <;> rfl
  rw [hF]

theorem orderedFKAmbientInsideConnection_increasingEvent (R : ℕ) (p q : OrderedContinuumFKPoint) :
    OrderedIncreasingEvent (orderedFKAmbientInsideConnection R p q) := by
  by_cases h : (∃ x : Site (2*R+1),orderedCenteredPhysicalSite R x=p.1) ∧
      (∃ y : Site (2*R+1),orderedCenteredPhysicalSite R y=q.1)
  · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
    rw [orderedFKAmbientInsideConnection_eq_registered R p q x y hx hy]
    let D (n : ℕ) : Set OrderedFKAmbientDyadicCode :=
      {C | fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict (orderedFKCenteredTag R) C) n)
        (x,halfOpenCircleCell (orderedFKDyadicMeshSize n) p.2.val)
        (y,halfOpenCircleCell (orderedFKDyadicMeshSize n) q.2.val)}
    change OrderedIncreasingEvent {C | ∀ᶠ n : ℕ in atTop,C∈D n}
    have he : {C | ∀ᶠ n : ℕ in atTop,C∈D n} = ⋃ m : ℕ,⋂ n : ℕ,D (m+n) := by
      ext C
      simp only [Set.mem_setOf_eq,Filter.eventually_atTop,Set.mem_iUnion,Set.mem_iInter]
      constructor
      · rintro ⟨m,hm⟩
        exact ⟨m,fun n=>hm _ (Nat.le_add_right _ _)⟩
      · rintro ⟨m,hm⟩
        refine ⟨m,fun n hn=>?_⟩
        have he : m+(n-m)=n := by omega
        simpa only [he] using hm (n-m)
    rw [he]
    apply orderedIncreasingEvent_iUnion
    intro m
    apply orderedIncreasingEvent_iInter
    intro n
    exact .atom (orderedFKAmbientDyadicConnection_increasingCylinder R (m+n) x y p.2.val q.2.val)
  · have he : orderedFKAmbientInsideConnection R p q=∅ := by
      ext C
      constructor
      · rintro ⟨x,y,hx,hy,_⟩
        exact (h ⟨⟨x,hx⟩,⟨y,hy⟩⟩).elim
      · simp
    rw [he]
    exact .atom ⟨∅,∅,isUpperSet_empty,rfl⟩

theorem orderedFKAmbientReached_increasingEvent (p q : OrderedContinuumFKPoint) :
    OrderedIncreasingEvent (orderedContinuumFKReached orderedFKAmbientInsideConnection p q) :=
  orderedIncreasingEvent_iUnion _ (fun R=>orderedFKAmbientInsideConnection_increasingEvent R p q)

theorem orderedFKAmbientRationalUnbounded_increasingEvent (p : OrderedContinuumFKPoint) :
    OrderedIncreasingEvent (orderedRationalFKUnbounded orderedFKAmbientInsideConnection p) := by
  unfold orderedRationalFKUnbounded
  apply orderedIncreasingEvent_iInter
  intro n
  apply orderedIncreasingEvent_iUnion
  intro j
  split
  · exact orderedFKAmbientReached_increasingEvent _ _
  · exact .atom ⟨∅,∅,isUpperSet_empty,rfl⟩

theorem orderedFKAmbientFree_unbounded_association
    (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (μ : ProbabilityMeasure OrderedFKAmbientDyadicCode)
    (hμ : OrderedMultitimeCylinderConvergence (fun R=>orderedFKAmbientFreeDyadicLaw R K hK g hg) μ)
    (hSupp : ∀ᵐ C ∂(μ:Measure OrderedFKAmbientDyadicCode),OrderedFKAmbientSimpleDecoded C)
    (p q : OrderedContinuumFKPoint) :
    OrderedEventAssociation (μ:Measure OrderedFKAmbientDyadicCode)
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection p)
      (orderedContinuumFKUnbounded orderedFKAmbientInsideConnection q) := by
  let ν : Measure OrderedFKAmbientDyadicCode := μ
  let R := orderedRationalFKUnbounded orderedFKAmbientInsideConnection
  let U := orderedContinuumFKUnbounded orderedFKAmbientInsideConnection
  have hA (z : OrderedContinuumFKPoint) : R z=ᵐ[ν] U z := by
    filter_upwards [orderedFKAmbientSameSiteRational_ae ν hSupp] with C hC
    exact propext (orderedRationalFKUnbounded_mem_iff orderedFKAmbientInsideConnection
      (orderedFKAmbientReached_equivalence C) hC z)
  have hB : (R p∩R q)=ᵐ[ν] (U p∩U q) := by
    filter_upwards [hA p,hA q] with C hp hq
    exact propext (and_congr (Iff.of_eq hp) (Iff.of_eq hq))
  have h := orderedEventAssociation_of_increasingCylinders ν
    (orderedFKAmbientFree_cylinder_association K g hK hg μ hμ)
    (orderedFKAmbientRationalUnbounded_increasingEvent p)
    (orderedFKAmbientRationalUnbounded_increasingEvent q)
  unfold OrderedEventAssociation at h ⊢
  change ν.real (U p)*ν.real (U q)≤ν.real (U p∩U q)
  rw [←measureReal_congr (hA p),←measureReal_congr (hA q),←measureReal_congr hB]
  exact h

end TFIMCKG
