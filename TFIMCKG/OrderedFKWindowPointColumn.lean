module
public import TFIMCKG.OrderedFKWindowJointAmbientLimit
public import TFIMCKG.OrderedWiredMarkedTraceStability

/-! A prescribed space-time point reaches an entire target column,
with no assumption that the source rod or target rod has no deaths.
The test also handles a set of boundary rods. It is measurable on the
ambient dyadic code and has the literal continuous marked interpretation
when the code is the physical finite Poisson readout. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology NNReal BigOperators

variable {V E : Type} [Fintype V] [Fintype E]

def orderedFKWindowPointColumnMesh (s d : E→V) {M : ℕ} (P : Set V)
    (x : V) (t : ℝ) (a : GraphFKEdge V E M→Bool) : Prop :=
  orderedFKHitsPin (graphFKSrc s) (graphFKDst d) a (Prod.fst ⁻¹' P) (x,halfOpenCircleCell M t)

def orderedFKWindowPointColumnDyadic (s d : E→V) (P : Set V)
    (x : V) (t : ℝ) (C : OrderedFKDyadicIndex (E⊕V)→Bool) (n : ℕ) : Prop :=
  orderedFKWindowPointColumnMesh s d P x t (orderedFKDyadicCodeMeshOpen C n)

def orderedFKWindowPointColumnEvent (s d : E→V) (P : Set V) (x : V) (t : ℝ)
    (f : E⊕V→OrderedFKAmbientTag) : Set OrderedFKAmbientDyadicCode :=
  {C | ∀ᶠ n : ℕ in atTop,orderedFKWindowPointColumnDyadic s d P x t (orderedFKDyadicRestrict f C) n}

def orderedFKWindowPointColumnGrid (s d : E→V) (P : Set V) (x : V) (t : ℝ)
    (f : E⊕V→OrderedFKAmbientTag) (n : ℕ) : Set OrderedFKAmbientDyadicCode :=
  {C | orderedFKWindowPointColumnDyadic s d P x t (orderedFKDyadicRestrict f C) n}

theorem orderedFKWindowPointColumnGrid_finite (s d : E→V) (P : Set V) (x : V) (t : ℝ)
    (f : E⊕V→OrderedFKAmbientTag) (n : ℕ) :
    OrderedFiniteRationalObservable ((orderedFKWindowPointColumnGrid s d P x t f n).indicator
      (1 : OrderedFKAmbientDyadicCode→ℝ)) := by
  let M := orderedFKDyadicMeshSize n
  let coord : GraphFKEdge V E M→OrderedFKDyadicIndex OrderedFKAmbientTag :=
    fun e=>match e with
      | .inl (a,t) => (f (.inl a),n,t.val)
      | .inr (a,t) => (f (.inr a),n,t.val)
  let F := fun w : GraphFKEdge V E M→Bool=>
    if orderedFKWindowPointColumnMesh s d P x t w then (1:ℝ) else 0
  convert orderedFiniteRationalObservable_of_queries coord F using 1
  funext C
  have he : C∘coord=orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict f C) n := by
    funext e
    rcases e with ⟨a,j⟩|⟨a,j⟩ <;> rfl
  unfold F
  rw [he]
  by_cases h : orderedFKWindowPointColumnMesh s d P x t
      (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict f C) n) <;>
    simp [Set.indicator,orderedFKWindowPointColumnGrid,orderedFKWindowPointColumnDyadic,h]

theorem orderedFKWindowPointColumnGrid_measurable (s d : E→V) (P : Set V) (x : V) (t : ℝ)
    (f : E⊕V→OrderedFKAmbientTag) (n : ℕ) :
    MeasurableSet (orderedFKWindowPointColumnGrid s d P x t f n) := by
  let D := orderedFKWindowPointColumnGrid s d P x t f n
  let F := D.indicator (1 : OrderedFKAmbientDyadicCode→ℝ)
  have hm : Measurable F :=
    orderedFiniteRationalObservable_measurable (orderedFKWindowPointColumnGrid_finite s d P x t f n)
  have he : D=F ⁻¹' ({1}:Set ℝ) := by
    ext C
    by_cases h : C∈D <;> simp [F,Set.indicator,h]
  change MeasurableSet D
  rw [he]
  exact hm (measurableSet_singleton 1)

theorem orderedFKWindowPointColumnEvent_measurable (s d : E→V) (P : Set V) (x : V) (t : ℝ)
    (f : E⊕V→OrderedFKAmbientTag) :
    MeasurableSet (orderedFKWindowPointColumnEvent s d P x t f) := by
  have he : orderedFKWindowPointColumnEvent s d P x t f=
      ⋃ N : ℕ,⋂ n : ℕ,⋂ _ : n≥N,orderedFKWindowPointColumnGrid s d P x t f n := by
    ext C
    simp [orderedFKWindowPointColumnEvent,orderedFKWindowPointColumnGrid,Filter.eventually_atTop]
  rw [he]
  exact MeasurableSet.iUnion (fun N=>MeasurableSet.iInter (fun n=>MeasurableSet.iInter
    (fun _ : n≥N=>orderedFKWindowPointColumnGrid_measurable s d P x t f n)))

omit [Fintype V] [Fintype E] in
theorem orderedFKWindowPointColumnGrid_mono (s d : E→V) (P : Set V) (x : V) (t : ℝ)
    (f : E⊕V→OrderedFKAmbientTag) (n : ℕ) {C D : OrderedFKAmbientDyadicCode} (h : C≤D) :
    C∈orderedFKWindowPointColumnGrid s d P x t f n →
      D∈orderedFKWindowPointColumnGrid s d P x t f n := by
  rintro ⟨y,hy,hp⟩
  exact ⟨y,hy,fkIntrinsicConnected_mono (orderedFKDyadicCodeMeshOpen_monotone n
    (fun z=>h (f z.1,z.2))) hp⟩

def orderedFKWindowPointColumnCircle [MeasurableSpace (E⊕V)]
    (s d : E→V) (P : Set V) (Q : Finset ℝ) (x : CircleGraphQuery V Q)
    (w : PoissonIIDMarks ((E⊕V)×ℝ)) : Prop :=
  (orderedCirclePinnedTrace s d P Q w).2 x=true

theorem orderedFKWindowPointColumn_eq_at_goodMesh [MeasurableSpace (E⊕V)]
    (s d : E→V) (P : Set V) (w : PoissonIIDMarks ((E⊕V)×ℝ)) (Q : Finset ℝ)
    (x : CircleGraphQuery V Q) (M : ℕ)
    (hW : ∀ j : Fin w.1,(w.2 j).2∈Set.Ico (0:ℝ) 1)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (hmono : StrictMono (halfOpenCircleCell M∘circleGraphPhases w Q))
    (hlast : ∀ i,halfOpenCircleCell M (circleGraphPhases w Q i)<Fin.last M) :
    orderedFKWindowPointColumnMesh s d P x.1 x.2.val (graphPoissonSampleOpen w.2 M) ↔
      orderedFKWindowPointColumnCircle s d P Q x w := by
  let S := circleGraphTimeSet w Q
  let t := circleGraphPhases w Q
  have hsur : Set.range t=S := S.range_orderEmbOfFin rfl
  have hunit (i : Fin S.card) : t i∈Set.Ico (0:ℝ) 1 := by
    have hi : t i∈S := S.orderEmbOfFin_mem rfl i
    rcases Finset.mem_union.mp hi with h|h
    · exact hQ _ h
    · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact hj ▸ hW j
  have hmark (j : Fin w.1) : ∃ i : Fin S.card,t i=(w.2 j).2 := by
    change (w.2 j).2∈Set.range t
    rw [hsur]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  obtain ⟨m,hm,hmax,hcell⟩ := orderedFKUniformPhaseEmbed t hmono hlast
  have hgrid := orderedFKCircleSampleGridBits_eq_marked_at w.2 t hunit hmark m hcell
  let t' := Fin.snoc (α:=fun _=>ℝ) t 1
  let br := fun e : E×Fin (S.card+1)=>circleSampleMarkedBits w.2 t' (.inl e.1,e.2)
  let de := fun e : V×Fin (S.card+1)=>circleSampleMarkedBits w.2 t' (.inr e.1,e.2)
  have hO : graphPoissonSampleOpen w.2 M=markedOpen (meshMarkedBits m br) (meshMarkedBits m de) := by
    unfold graphPoissonSampleOpen
    rw [hgrid]
    rfl
  have hs : graphFKSrc (M:=M) s=markedSrc (P:=Fin (M+1)) s := by funext e; cases e <;> rfl
  have hd : graphFKDst (M:=M) d=markedDst d (fun i : Fin (M+1)=>i+1) := by funext e; cases e <;> rfl
  let i := circleGraphTimeIndex w Q x.2.val x.2.property
  have ht : t i=x.2.val := by
    let o := S.orderIsoOfFin (k:=S.card) rfl
    let u : S := ⟨x.2.val,Finset.mem_union_left _ x.2.property⟩
    exact congrArg Subtype.val (o.apply_symm_apply u)
  have hi : m i.castSucc=halfOpenCircleCell M x.2.val := by rw [hcell i,ht]
  have hp : ((meshMarkedEquiv m hm hmax).symm (m i.castSucc)).1=i.castSucc := by
    have he : (meshMarkedEquiv m hm hmax) ⟨i.castSucc,Fin.last _⟩=m i.castSucc :=
      meshMarkedEmbed_last m hm i.castSucc
    rw [←he,Equiv.symm_apply_apply]
  unfold orderedFKWindowPointColumnCircle orderedCirclePinnedTrace orderedFKPinnedTrace
    orderedFKWindowPointColumnMesh
  dsimp only
  rw [decide_eq_true_eq,←hi,hO,hs,hd]
  simpa only [hp,i,br,de,t',t,graphPoissonMarkedOpen] using
    orderedMesh_hitsColumn_iff_phase m hm hmax s d br de P x.1 (m i.castSucc)

end TFIMCKG
