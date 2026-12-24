module
public import TFIMCKG.OrderedFKDyadicNativeConnectivity
public import TFIMCKG.OrderedFKFaceArmStabilization
public import TFIMCKG.CriticalPinnedGhostGraph

/-! One fixed intrinsic physical graph, with a finite family of positive
connection tests. Point queries use the common real observation set Q.
A hit in an enumerated target window uses only those exact registered
targets; whole-column hits are separate and really quantify all clocks.
The shared mask only closes spatial edges and does not change temporal
death conventions. No moving-window convergence is asserted. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory Set
open scoped Classical BigOperators Topology

variable {V E Γ I H : Type}

/-- Each constructor is an increasing graph event. The hit alternatives
may be empty; conjunction over an empty selected family is true. -/
inductive OrderedFKWindowAtom (V E : Type) (Q : Finset ℝ) where
  | pair (x y : CircleGraphQuery V Q)
  | hit (x : CircleGraphQuery V Q) (targets : Finset (CircleGraphQuery V Q))
  | strip (mask : E→Bool) (A B : V→Prop)
  | clearArm (A B : V→Prop)

def orderedFKWindowAtom_mesh (s d : E→V) (Q : Finset ℝ) {M : ℕ}
    (A : OrderedFKWindowAtom V E Q) (ω : GraphFKEdge V E M→Bool) : Prop :=
  match A with
  | .pair x y => meshCircleQueries M s d Q ω x y=true
  | .hit x T => ∃ y∈T,meshCircleQueries M s d Q ω x y=true
  | .strip H A B => meshMaskedColumnCross s d H A B ω
  | .clearArm A B => orderedMeshFaceArmAsCross s d A B ω

def orderedFKWindowJoint_mesh (s d : E→V) (Q : Finset ℝ) {M : ℕ}
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q) (ω : GraphFKEdge V E M→Bool) : Prop :=
  ∀ i∈S,orderedFKWindowAtom_mesh s d Q (A i) ω

private theorem orderedFKMeshCircleQuery_mono (s d : E→V) (Q : Finset ℝ) {M : ℕ}
    {ω η : GraphFKEdge V E M→Bool} (h : ω≤η)
    {x y : CircleGraphQuery V Q} (hxy : meshCircleQueries M s d Q ω x y=true) :
    meshCircleQueries M s d Q η x y=true := by
  unfold meshCircleQueries at hxy ⊢
  exact decide_eq_true (fkIntrinsicConnected_mono h (of_decide_eq_true hxy))

private theorem orderedFKMaskedGraphMesh_mono {M : ℕ} (H : E→Bool)
    {ω η : GraphFKEdge V E M→Bool} (h : ω≤η) :
    maskedGraphMesh H ω≤maskedGraphMesh H η := by
  rintro (⟨e,t⟩|⟨x,t⟩)
  · change (H e && ω (.inl (e,t)))≤(H e && η (.inl (e,t)))
    cases hH : H e
    · simp
    · simpa [hH] using h (.inl (e,t))
  · exact h (.inr (x,t))

private theorem orderedFKWindowStrip_mono (s d : E→V) (H : E→Bool) (A B : V→Prop) {M : ℕ}
    {ω η : GraphFKEdge V E M→Bool} (h : ω≤η) :
    meshMaskedColumnCross s d H A B ω → meshMaskedColumnCross s d H A B η := by
  rintro ⟨x,y,hA,hB,hC⟩
  exact ⟨x,y,hA,hB,fkIntrinsicConnected_mono (orderedFKMaskedGraphMesh_mono H h) hC⟩

theorem orderedFKWindowAtom_mesh_mono (s d : E→V) (Q : Finset ℝ) {M : ℕ}
    (A : OrderedFKWindowAtom V E Q) {ω η : GraphFKEdge V E M→Bool} (h : ω≤η) :
    orderedFKWindowAtom_mesh s d Q A ω → orderedFKWindowAtom_mesh s d Q A η := by
  cases A with
  | pair x y => exact orderedFKMeshCircleQuery_mono s d Q h
  | hit x T =>
    rintro ⟨y,hy,hxy⟩
    exact ⟨y,hy,orderedFKMeshCircleQuery_mono s d Q h hxy⟩
  | strip H A B => exact orderedFKWindowStrip_mono s d H A B h
  | clearArm A B =>
    rintro ⟨x,hx,hClear,hCross⟩
    refine ⟨x,hx,?_,orderedFKWindowStrip_mono s d _ _ _ h hCross⟩
    intro t
    have ht := h (.inr (x,t))
    rw [hClear t] at ht
    cases he : η (.inr (x,t))
    · rw [he] at ht
      exact ((by decide : ¬((true:Bool)≤false)) ht).elim
    · rfl

theorem orderedFKWindowJoint_mesh_mono (s d : E→V) (Q : Finset ℝ) {M : ℕ}
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q)
    {ω η : GraphFKEdge V E M→Bool} (h : ω≤η) :
    orderedFKWindowJoint_mesh s d Q S A ω → orderedFKWindowJoint_mesh s d Q S A η :=
  fun hJoint i hi=>orderedFKWindowAtom_mesh_mono s d Q (A i) h (hJoint i hi)

/-- Tests whether a physical starting column reaches the virtual ghost
column using the native augmented incidence, including the actual
supplied ghost bridge labels. The ghost is not wired by this evaluator. -/
def orderedFKVirtualGhostHitAtom (Q : Finset ℝ) (mask : E⊕H→Bool) (A : V→Prop) :
    OrderedFKWindowAtom (V⊕Unit) (E⊕H) Q :=
  .strip mask (Sum.elim A (fun _=>False)) (Sum.elim (fun _=>False) (fun _=>True))

theorem orderedFKVirtualGhostHitAtom_mesh_exact (s d : E→V) (line : H→V)
    (Q : Finset ℝ) {M : ℕ} (mask : E⊕H→Bool) (A : V→Prop)
    (ω : GraphFKEdge (V⊕Unit) (E⊕H) M→Bool) :
    orderedFKWindowAtom_mesh (ghostFieldGraphSrc s line) (ghostFieldGraphDst d) Q
      (orderedFKVirtualGhostHitAtom Q mask A) ω ↔
      ∃ (v : V) (t u : Fin (M+1)),A v ∧
        fkIntrinsicConnected (graphFKSrc (ghostFieldGraphSrc s line))
          (graphFKDst (ghostFieldGraphDst d)) (maskedGraphMesh mask ω)
          (.inl v,t) (.inr (),u) := by
  change meshMaskedColumnCross (ghostFieldGraphSrc s line) (ghostFieldGraphDst d) mask
    (Sum.elim A (fun _=>False)) (Sum.elim (fun _=>False) (fun _=>True)) ω ↔ _
  constructor
  · rintro ⟨⟨v,t⟩,⟨z,u⟩,hv,hz,h⟩
    cases v with
    | inl x =>
      cases z with
      | inl y => exact hz.elim
      | inr y => cases y; exact ⟨x,t,u,hv,h⟩
    | inr x => exact hv.elim
  · rintro ⟨v,t,u,hv,h⟩
    exact ⟨(.inl v,t),(.inr (),u),hv,trivial,h⟩

def orderedFKWindowJoint_dyadic (s d : E→V) (Q : Finset ℝ)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q)
    (C : OrderedFKDyadicIndex (E⊕V)→Bool) (n : ℕ) : Prop :=
  orderedFKWindowJoint_mesh s d Q S A (orderedFKDyadicCodeMeshOpen C n)

theorem orderedFKWindowJoint_dyadic_mono (s d : E→V) (Q : Finset ℝ)
    (S : Finset I) (A : I→OrderedFKWindowAtom V E Q)
    {C D : OrderedFKDyadicIndex (E⊕V)→Bool} (h : C≤D) (n : ℕ) :
    orderedFKWindowJoint_dyadic s d Q S A C n →
      orderedFKWindowJoint_dyadic s d Q S A D n :=
  orderedFKWindowJoint_mesh_mono s d Q S A (orderedFKDyadicCodeMeshOpen_monotone n h)

theorem orderedFKWindowJoint_dyadic_measurable [Fintype V] [Fintype E]
    (s d : E→V) (Q : Finset ℝ) (S : Finset I) (A : I→OrderedFKWindowAtom V E Q) (n : ℕ) :
    MeasurableSet {C | orderedFKWindowJoint_dyadic s d Q S A C n} := by
  let M := orderedFKDyadicMeshSize n
  let J : (GraphFKEdge V E M→Bool)→Bool := fun ω=>decide (orderedFKWindowJoint_mesh s d Q S A ω)
  have hA : Measurable (fun C : OrderedFKDyadicIndex (E⊕V)→Bool=>orderedFKDyadicCodeMeshOpen C n) := by
    apply Measurable.of_eval
    rintro (⟨a,j⟩|⟨a,j⟩)
    · exact measurable_pi_apply ((Sum.inl a : E⊕V),n,j.val)
    · exact measurable_pi_apply ((Sum.inr a : E⊕V),n,j.val)
  have he : {C | orderedFKWindowJoint_dyadic s d Q S A C n} =
      (J ∘ fun C=>orderedFKDyadicCodeMeshOpen C n) ⁻¹' ({true} : Set Bool) := by
    ext C
    simp [J,orderedFKWindowJoint_dyadic]
  rw [he]
  exact ((measurable_of_finite J).comp hA) (measurableSet_singleton _)

end TFIMCKG
