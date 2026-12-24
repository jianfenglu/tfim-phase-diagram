module
public import TFIMCKG.OrderedBandWitness
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Use the actual measured block signs for the primal open graph.
After a nonempty open crossing, its physical nearest-neighbor
path support is monochromatic. No external FK spin label is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {Block : Type*}

def orderedMeasuredOpenGraph (G : SimpleGraph Block) (labels : OrderedBlockLabels Block) :
    SimpleGraph Block where
  Adj x y := G.Adj x y ∧ ∃ s : Bool, labels x=some s ∧ labels y=some s
  symm := ⟨fun _ _ h => ⟨h.1.symm, by obtain ⟨s,hs,ht⟩ := h.2; exact ⟨s,ht,hs⟩⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

def orderedPhysicalCrossingPaths (G : SimpleGraph Block) (Left Right : Block→Prop) :
    Set (Set Block) :=
  {P | ∃ a b,Left a ∧ Right b ∧ ∃ p : G.Walk a b,p.IsPath ∧ P={x | x∈p.support}}

theorem orderedMeasuredOpenGraph_le (G : SimpleGraph Block) (labels : OrderedBlockLabels Block) :
    orderedMeasuredOpenGraph G labels≤G :=
  fun _ _ h=>h.1

theorem orderedMeasuredWalk_labels_constant (G : SimpleGraph Block) (labels : OrderedBlockLabels Block)
    {a b : Block} (p : (orderedMeasuredOpenGraph G labels).Walk a b)
    (s : Bool) (hs : labels a=some s) :
    ∀ x∈p.support,labels x=some s := by
  induction p with
  | nil => intro x hx; simp only [SimpleGraph.Walk.support_nil,List.mem_singleton] at hx; simpa [hx] using hs
  | @cons x y z h p ih =>
    have h' : labels y=some s := by
      obtain ⟨t,hx,hy⟩ := h.2
      have ht : t=s := Option.some.inj (hx.symm.trans hs)
      exact hy.trans (congrArg some ht)
    intro t ht
    simp only [SimpleGraph.Walk.support_cons,List.mem_cons] at ht
    exact ht.elim (fun hr => hr.symm ▸ hs) (fun hr => ih h' t hr)

theorem orderedMeasuredOpen_crossing_gives_signed_path (G : SimpleGraph Block)
    (labels : OrderedBlockLabels Block) (Left Right : Block→Prop)
    (hDisj : ∀ x,Left x→¬Right x)
    (h : ∃ a b,Left a ∧ Right b ∧ (orderedMeasuredOpenGraph G labels).Reachable a b) :
    ∃ P∈orderedPhysicalCrossingPaths G Left Right,∃ s,monochromaticPath labels P s := by
  obtain ⟨a,b,hA,hB,hR⟩ := h
  obtain ⟨p,hp⟩ := hR.exists_isPath
  have hSeed : ∃ s : Bool,labels a=some s := by
    cases p with
    | nil => exact (hDisj a hA hB).elim
    | cons h _ => obtain ⟨s,hs,_⟩ := h.2; exact ⟨s,hs⟩
  obtain ⟨s,hs⟩ := hSeed
  let incl := orderedMeasuredOpenGraph_le G labels
  let q := p.mapLe incl
  let P : Set Block := {x | x∈q.support}
  have hP : P∈orderedPhysicalCrossingPaths G Left Right := ⟨a,b,hA,hB,q,hp.mapLe _,rfl⟩
  refine ⟨P,hP,s,?_⟩
  intro x hx
  change x∈q.support at hx
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at hx
  exact orderedMeasuredWalk_labels_constant G labels p s hs x hx

end TFIMCKG
