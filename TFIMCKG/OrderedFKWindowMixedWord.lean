module
public import TFIMCKG.OrderedFKWindowPointColumnStable
public import TFIMCKG.OrderedFKFiniteEventWordSqueeze
public import TFIMCKG.OrderedFKAmbientWiredFixedWindow

/-! A fixed window can carry both point-to-point connectivity and
point-to-whole-rod hits, and test arbitrary Boolean combinations of
them, including the OR appearing in the wired pair envelope. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter Set MeasureTheory
open scoped Classical Topology BigOperators ENNReal NNReal

abbrev OrderedFKWindowMixedAtom (V E : Type) (Q : Finset ℝ) :=
  OrderedFKWindowAtom V E Q ⊕ (CircleGraphQuery V Q × Set V)

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
  [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)]

def orderedFKWindowMixedAtom_mesh (s d : E→V) (Q : Finset ℝ) {M : ℕ}
    (A : OrderedFKWindowMixedAtom V E Q) (w : GraphFKEdge V E M→Bool) : Prop :=
  match A with
  | .inl a=>orderedFKWindowAtom_mesh s d Q a w
  | .inr (x,P)=>orderedFKWindowPointColumnMesh s d P x.1 x.2.val w

def orderedFKWindowMixedAtom_grid (s d : E→V) (Q : Finset ℝ)
    (f : E⊕V→OrderedFKAmbientTag) (A : OrderedFKWindowMixedAtom V E Q) (n : ℕ) :
    Set OrderedFKAmbientDyadicCode :=
  {C | orderedFKWindowMixedAtom_mesh s d Q A
    (orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict f C) n)}

def orderedFKWindowMixedAtom_event (s d : E→V) (Q : Finset ℝ)
    (f : E⊕V→OrderedFKAmbientTag) (A : OrderedFKWindowMixedAtom V E Q) :
    Set OrderedFKAmbientDyadicCode :=
  {C | ∀ᶠ n : ℕ in atTop,C∈orderedFKWindowMixedAtom_grid s d Q f A n}

theorem orderedFKWindowMixedAtom_eq_of_goodMesh (s d : E→V) (Q : Finset ℝ)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1)
    (f : E⊕V→OrderedFKAmbientTag) (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (A : OrderedFKWindowMixedAtom V E Q) (C : OrderedFKAmbientDyadicCode) (hC : OrderedFKAmbientSimpleDecoded C)
    (n : ℕ)
    (hSep : Set.InjOn (halfOpenCircleCell (orderedFKDyadicMeshSize n)) (Q:Set ℝ))
    (hLast : ∀ q∈Q,halfOpenCircleCell (orderedFKDyadicMeshSize n) q<Fin.last (orderedFKDyadicMeshSize n))
    (hGood : C∉orderedFKWindowBadMesh orderedFKAmbientIsDeath
        (orderedFKWindowTagSet f) (orderedFKWindowQueryCells Q n) n) :
    C∈orderedFKWindowMixedAtom_grid s d Q f A n ↔
      C∈orderedFKWindowMixedAtom_event s d Q f A := by
  rcases A with a|⟨x,P⟩
  · simpa [orderedFKWindowMixedAtom_grid,orderedFKWindowMixedAtom_event,orderedFKWindowMixedAtom_mesh,
      orderedFKWindowJoint_eventual,orderedFKWindowJoint_dyadic,orderedFKWindowJoint_mesh] using
      orderedFKWindowJoint_dyadic_eq_eventual_on_goodMesh s d Q hQ C hC f hf n hSep hLast hGood
        (Finset.univ : Finset Unit) (fun _=>a)
  · exact orderedFKWindowPointColumn_dyadic_eq_eventual_on_goodMesh s d P Q hQ C hC f hf n
      hSep hLast hGood x

omit [Fintype I] [MeasurableSpace (E⊕V)] [MeasurableSingletonClass (E⊕V)] in
theorem orderedFKWindowMixedWordGrid_finite (s d : E→V) (Q : Finset ℝ)
    (f : E⊕V→OrderedFKAmbientTag) (A : I→OrderedFKWindowMixedAtom V E Q)
    (B : Set (I→Bool)) (n : ℕ) :
    OrderedFiniteRationalObservable ((orderedFKEventWordSet (fun i=>orderedFKWindowMixedAtom_grid s d Q f (A i) n) B).indicator
      (1 : OrderedFKAmbientDyadicCode→ℝ)) := by
  let M := orderedFKDyadicMeshSize n
  let coord : GraphFKEdge V E M→OrderedFKDyadicIndex OrderedFKAmbientTag :=
    fun e=>match e with
      | .inl (a,t) => (f (.inl a),n,t.val)
      | .inr (a,t) => (f (.inr a),n,t.val)
  let F (w : GraphFKEdge V E M→Bool) :=
    if (fun i=>decide (orderedFKWindowMixedAtom_mesh s d Q (A i) w))∈B then (1:ℝ) else 0
  convert orderedFiniteRationalObservable_of_queries coord F using 1
  funext C
  have he : C∘coord=orderedFKDyadicCodeMeshOpen (orderedFKDyadicRestrict f C) n := by
    funext e
    rcases e with ⟨a,j⟩|⟨a,j⟩ <;> rfl
  unfold F
  rw [he]
  rfl

omit [Fintype I] in
theorem orderedFKWindowMixedWord_goodMesh (s d : E→V) (Q : Finset ℝ)
    (hQ : ∀ q∈Q,q∈Set.Ico (0:ℝ) 1) (f : E⊕V→OrderedFKAmbientTag)
    (hf : ∀ a,orderedFKAmbientIsDeath (f a)=orderedFKTagIsDeath a)
    (A : I→OrderedFKWindowMixedAtom V E Q) (B : Set (I→Bool)) (n : ℕ)
    (C : OrderedFKAmbientDyadicCode) (hC : OrderedFKAmbientSimpleDecoded C)
    (hSep : Set.InjOn (halfOpenCircleCell (orderedFKDyadicMeshSize n)) (Q:Set ℝ))
    (hLast : ∀ q∈Q,halfOpenCircleCell (orderedFKDyadicMeshSize n) q<Fin.last (orderedFKDyadicMeshSize n))
    (hGood : C∉orderedFKWindowBadMesh orderedFKAmbientIsDeath
        (orderedFKWindowTagSet f) (orderedFKWindowQueryCells Q n) n) :
    C∈orderedFKEventWordSet (fun i=>orderedFKWindowMixedAtom_grid s d Q f (A i) n) B ↔
      C∈orderedFKEventWordSet (fun i=>orderedFKWindowMixedAtom_event s d Q f (A i)) B := by
  have h : orderedFKEventWord (fun i=>orderedFKWindowMixedAtom_grid s d Q f (A i) n) C=
      orderedFKEventWord (fun i=>orderedFKWindowMixedAtom_event s d Q f (A i)) C := by
    funext i
    apply decide_eq_decide.mpr
    exact orderedFKWindowMixedAtom_eq_of_goodMesh s d Q hQ f hf (A i) C hC n hSep hLast hGood
  change orderedFKEventWord _ C∈B ↔ orderedFKEventWord _ C∈B
  rw [h]

end TFIMCKG
