module
public import TFIMCKG.FlagLightConePruning

/-! # The O(r) light cone per parallel physical CKG layer

A layer of pairwise disjoint padded cells grows the truncated cone by only
one hop, regardless of the number of gates in the layer. At the physical
TFIM lattice level each such hop costs at most 10r in graph distance, on the
free square as well as on the torus.
-/
@[expose] public noncomputable section
namespace TFIMCKG
variable {I : Type*} [DecidableEq I]

/-- No cell can be triggered by an earlier cell in the same independent layer. -/
theorem flagReach_parallel_source (seed : I→Prop) (touch : I→I→Prop) (l : List I)
    (ind : l.Pairwise (fun i j => ¬touch i j)) (prev : List (FlagInstruction I)) {i : I}
    (hi : i∈flagReach seed touch ((l.map FlagInstruction.gate)++prev)) :
    i∈flagReach seed touch prev ∨ (i∈l ∧ flagHits seed touch i (flagReach seed touch prev)) := by
  classical
  induction l generalizing i with
  | nil => exact Or.inl hi
  | cons j l ih =>
    have hh := List.pairwise_cons.mp ind
    simp only [List.map_cons,List.cons_append,flagReach] at hi
    split_ifs at hi with h
    · rcases Finset.mem_insert.mp hi with rfl|hi
      · refine Or.inr ⟨List.mem_cons_self,?_⟩
        rcases h with hs|⟨k,hk,hw⟩
        · exact Or.inl hs
        · rcases ih hh.2 hk with hk|hk
          · exact Or.inr ⟨k,hk,hw⟩
          · exact False.elim (hh.1 k hk.1 hw)
      · exact (ih hh.2 hi).imp_right (fun e => ⟨List.mem_cons_of_mem _ e.1,e.2⟩)
    · exact (ih hh.2 hi).imp_right (fun e => ⟨List.mem_cons_of_mem _ e.1,e.2⟩)

variable {L r : ℕ}
def paddedCellTouch (b : Boundary) (hr : 0<r) (hL : r≤L) (u v : SpinCellLabel L r) : Prop :=
  u=v ∨ ¬Disjoint (spinCellPadded b hr hL u) (spinCellPadded b hr hL v)

theorem paddedCellTouch_dist (b : Boundary) (hr : 0<r) (hL : r≤L)
    {u v : SpinCellLabel L r} (h : paddedCellTouch b hr hL u v) :
    (tfimCutGraph L b).dist (spinCellAnchor hr u) (spinCellAnchor hr v) ≤ 10*r := by
  rcases h with rfl|h
  · simp
  · obtain ⟨z,hu,hv⟩ := Finset.not_disjoint_iff.mp h
    have h1 := spinCellPadded_dist_lt b hr hL hu
    have h2 := spinCellPadded_dist_lt b hr hL hv
    rw [SimpleGraph.dist_comm] at h2
    apply ((tfimCutGraph_reachable b (spinCellAnchor hr u) z).dist_triangle_left _).trans
    omega

inductive FlagLayer (I : Type*) where
  | cells : List I → FlagLayer I
  | mirror : FlagLayer I

def flagLayerWord : List (FlagLayer I) → List (FlagInstruction I)
  | [] => []
  | .cells l :: p => l.map FlagInstruction.gate ++ flagLayerWord p
  | .mirror :: p => .mirror :: flagLayerWord p

def flagLayerParallel (touch : I→I→Prop) : FlagLayer I → Prop
  | .cells l => l.Pairwise (fun i j => ¬touch i j)
  | .mirror => True

/-- A retained padded cell lies within 10r × number of layers (plus 5r
inside the cell) of the physical source. Mirrors need not grow the support;
the stated bound harmlessly charges them one layer. -/
theorem flagReach_physical_layer_dist (b : Boundary) (hr : 0<r) (hL : r≤L)
    (y : Site L) (p : List (FlagLayer (SpinCellLabel L r)))
    (hp : ∀z∈p, flagLayerParallel (paddedCellTouch b hr hL) z)
    {u : SpinCellLabel L r}
    (hu : u∈flagReach (fun u => y∈spinCellPadded b hr hL u) (paddedCellTouch b hr hL) (flagLayerWord p)) :
    (tfimCutGraph L b).dist y (spinCellAnchor hr u) ≤ p.length*(10*r) := by
  induction p generalizing u with
  | nil => exact False.elim (Finset.notMem_empty u hu)
  | cons l p ih =>
    have hprev := fun z hz => hp z (List.mem_cons_of_mem l hz)
    have he : (l::p).length*(10*r) = p.length*(10*r)+10*r := by simp [Nat.add_mul]
    rw [he]
    cases l with
    | mirror => exact (ih hprev hu).trans (Nat.le_add_right _ _)
    | cells a =>
      rcases flagReach_parallel_source _ _ a (hp _ List.mem_cons_self) _ hu with h|⟨_,h⟩
      · exact (ih hprev h).trans (Nat.le_add_right _ _)
      · rcases h with hs|⟨k,hk,ht⟩
        · have h1 := spinCellPadded_dist_lt b hr hL hs
          rw [SimpleGraph.dist_comm] at h1; omega
        · have h1 := ih hprev hk
          have h2 := paddedCellTouch_dist b hr hL ht
          rw [SimpleGraph.dist_comm] at h2
          exact ((tfimCutGraph_reachable b y (spinCellAnchor hr k)).dist_triangle_left _).trans (Nat.add_le_add h1 h2)

/-- Quantitative criterion for the source and every retained gate to be
spatially disjoint from the readout. -/
theorem flagReach_far_readout (b : Boundary) (hr : 0<r) (hL : r≤L) (x y : Site L)
    (p : List (FlagLayer (SpinCellLabel L r)))
    (hp : ∀z∈p, flagLayerParallel (paddedCellTouch b hr hL) z)
    (hxy : p.length*(10*r)+5*r ≤ (tfimCutGraph L b).dist y x) {u : SpinCellLabel L r}
    (hu : u∈flagReach (fun u => y∈spinCellPadded b hr hL u) (paddedCellTouch b hr hL) (flagLayerWord p)) :
    x ∉ spinCellPadded b hr hL u := by
  intro hx
  have h1 := flagReach_physical_layer_dist b hr hL y p hp hu
  have h2 := spinCellPadded_dist_lt b hr hL hx
  have h3 := (tfimCutGraph_reachable b y (spinCellAnchor hr u)).dist_triangle_left x
  omega
end TFIMCKG
