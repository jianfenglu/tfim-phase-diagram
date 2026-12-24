module
public import TFIMCKG.OrderedFKDyadicPhysicalCylinderLimit
public import TFIMCKG.OrderedFKDomainEvent

/-! Actual positive dyadic cylinders are increasing in the open-edge
order (bridge occupancy, death vacancy). Under a same-coupling free
domain embedding their probabilities increase, first on a common
physical Trotter mesh and then in the native continuum law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology NNReal BigOperators

private theorem orderedBool_true_of_le {p q : Bool} (h : p≤q) (hp : p=true) : q=true := by
  cases p <;> cases q <;> simp_all
  exact (by decide : ¬((true:Bool)≤false)) h

private theorem orderedBool_false_of_le {p q : Bool} (h : p≤q) (hq : q=false) : p=false := by
  cases p <;> cases q <;> simp_all
  exact (by decide : ¬((true:Bool)≤false)) h

variable {V W E G I : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype G] [Fintype I]

def orderedFKDyadicReindex (ev : V↪W) (ee : E↪G) :
    OrderedFKDyadicIndex (E⊕V)→OrderedFKDyadicIndex (G⊕W) :=
  fun z=>(Sum.map ee ev z.1,z.2)

theorem orderedFKMeshDyadicCode_true_mono {M : ℕ}
    {a b : GraphFKEdge V E M→Bool} (hab : a≤b)
    (z : OrderedFKDyadicIndex (E⊕V)) :
    orderedFKMeshDyadicCode M a z=true → orderedFKMeshDyadicCode M b z=true := by
  rcases z with ⟨tag,n,k⟩
  let z : OrderedFKDyadicIndex (E⊕V) := (tag,n,k)
  change orderedFKMeshDyadicCode M a z=true → orderedFKMeshDyadicCode M b z=true
  cases tag with
  | inl e =>
    by_cases h : orderedFKMeshDyadicOccupies M a z
    · have H : orderedFKMeshDyadicOccupies M b z := by
        obtain ⟨j,hb,hu,hm⟩ := h
        exact ⟨j,hb,hu,orderedBool_true_of_le (hab _) hm⟩
      simp [orderedFKMeshDyadicCode,show orderedFKTagIsDeath z.1=false from rfl,h,H]
    · simp [orderedFKMeshDyadicCode,show orderedFKTagIsDeath z.1=false from rfl,h]
  | inr x =>
    by_cases H : orderedFKMeshDyadicOccupies M b z
    · have h : orderedFKMeshDyadicOccupies M a z := by
        obtain ⟨j,hb,hu,hm⟩ := H
        exact ⟨j,hb,hu,orderedBool_false_of_le (hab _) hm⟩
      simp [orderedFKMeshDyadicCode,show orderedFKTagIsDeath z.1=true from rfl,h]
    · simp [orderedFKMeshDyadicCode,show orderedFKTagIsDeath z.1=true from rfl,H]

theorem orderedFKMeshDyadicCode_reindex {M : ℕ} (ev : V↪W) (ee : E↪G)
    (a : GraphFKEdge W G M→Bool) (z : OrderedFKDyadicIndex (E⊕V)) :
    orderedFKMeshDyadicCode M
      (a ∘ ((ee.prodMap (Function.Embedding.refl (Fin (M+1)))).sumMap
        (ev.prodMap (Function.Embedding.refl (Fin (M+1)))))) z =
      orderedFKMeshDyadicCode M a (orderedFKDyadicReindex ev ee z) := by
  rcases z with ⟨tag,n,k⟩
  cases tag <;> rfl

def orderedFKDyadicPositiveMesh {M : ℕ} (q : I→OrderedFKDyadicIndex (E⊕V))
    (a : GraphFKEdge V E M→Bool) : ℝ :=
  if ∀ i,orderedFKMeshDyadicCode M a (q i)=true then 1 else 0

theorem orderedFKDyadicPositiveMesh_complement_antitone {M : ℕ}
    (q : I→OrderedFKDyadicIndex (E⊕V)) :
    Antitone (fun a : GraphFKEdge V E M→Bool=>1-orderedFKDyadicPositiveMesh q a) := by
  intro a b hab
  by_cases ha : ∀ i,orderedFKMeshDyadicCode M a (q i)=true
  · have hb (i : I) := orderedFKMeshDyadicCode_true_mono hab (q i) (ha i)
    simp [orderedFKDyadicPositiveMesh,ha,hb]
  · by_cases hb : ∀ i,orderedFKMeshDyadicCode M b (q i)=true <;>
      simp [orderedFKDyadicPositiveMesh,ha,hb]

theorem orderedFKDyadicPositiveMesh_complement_le_one {M : ℕ}
    (q : I→OrderedFKDyadicIndex (E⊕V)) (a : GraphFKEdge V E M→Bool) :
    1-orderedFKDyadicPositiveMesh q a≤1 := by
  unfold orderedFKDyadicPositiveMesh
  split <;> norm_num

private theorem orderedFKDyadicAverage_one_sub (s d : E→V) (J : E→ℝ) (hJ : ∀ e,0≤J e)
    (A : (E→Bool)→ℝ) :
    fkFreeAverage s d J (fun a=>1-A a)=1-fkFreeAverage s d J A := by
  unfold fkFreeAverage
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,sub_div]
  congr 1
  exact div_self (fkFreePartition_pos s d J hJ).ne'

theorem orderedFKDyadicPositiveMesh_embedding (M : ℕ)
    (ev : V↪W) (ee : E↪G) (s d : E→V) (S D : G→W)
    (hi : ∀ e,(ev (s e)=S (ee e) ∧ ev (d e)=D (ee e)) ∨
      (ev (s e)=D (ee e) ∧ ev (d e)=S (ee e)))
    (J : E→ℝ) (K : G→ℝ) (hJ : ∀ e,J e=K (ee e)) (hK : ∀ e,0≤K e)
    (g : ℝ) (hg : 0<g) (q : I→OrderedFKDyadicIndex (E⊕V)) :
    fkFreeAverage (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g)
      (orderedFKDyadicPositiveMesh q)≤
    fkFreeAverage (graphFKSrc S) (graphFKDst D) (graphFKCoupling M K g)
      (orderedFKDyadicPositiveMesh (orderedFKDyadicReindex ev ee∘q)) := by
  let et := Function.Embedding.refl (Fin (M+1))
  let ep : GraphFKVertex V M↪GraphFKVertex W M := ev.prodMap et
  let ef : GraphFKEdge V E M↪GraphFKEdge W G M := (ee.prodMap et).sumMap ep
  have hc (e : GraphFKEdge V E M) :
      (ep (graphFKSrc s e)=graphFKSrc S (ef e) ∧ ep (graphFKDst d e)=graphFKDst D (ef e)) ∨
      (ep (graphFKSrc s e)=graphFKDst D (ef e) ∧ ep (graphFKDst d e)=graphFKSrc S (ef e)) := by
    rcases e with ⟨e,t⟩|⟨e,t⟩
    · rcases hi e with hh|hh
      · exact .inl ⟨congrArg (fun z=>(z,t)) hh.1,congrArg (fun z=>(z,t)) hh.2⟩
      · exact .inr ⟨congrArg (fun z=>(z,t)) hh.1,congrArg (fun z=>(z,t)) hh.2⟩
    · exact .inl ⟨rfl,rfl⟩
  have hcouple (e : GraphFKEdge V E M) : graphFKCoupling M J g e=graphFKCoupling M K g (ef e) := by
    rcases e with ⟨e,t⟩|⟨e,t⟩
    · change J e / _=K (ee e) / _
      rw [hJ]
    · rfl
  let A := fun a : GraphFKEdge V E M→Bool=>1-orderedFKDyadicPositiveMesh q a
  have h := orderedFKAverage_injective_decreasing ep ef (graphFKSrc s) (graphFKDst d)
    (graphFKSrc S) (graphFKDst D) (graphFKCoupling M J g) (graphFKCoupling M K g) hc hcouple
    (graphFKCoupling_nonneg M K g hg hK) A (orderedFKDyadicPositiveMesh_complement_antitone q)
    (orderedFKDyadicPositiveMesh_complement_le_one q)
  have hA (a : GraphFKEdge W G M→Bool) : A (a∘ef)=
      1-orderedFKDyadicPositiveMesh (orderedFKDyadicReindex ev ee∘q) a := by
    unfold A orderedFKDyadicPositiveMesh
    simp only [ef,ep,et,orderedFKMeshDyadicCode_reindex,Function.comp_apply]
  simp_rw [hA] at h
  rw [orderedFKDyadicAverage_one_sub _ _ _ (graphFKCoupling_nonneg M K g hg hK),
    orderedFKDyadicAverage_one_sub _ _ _ (graphFKCoupling_nonneg M J g hg (fun e => (hJ e).symm ▸ hK (ee e)))] at h
  linarith only [h]

end TFIMCKG
