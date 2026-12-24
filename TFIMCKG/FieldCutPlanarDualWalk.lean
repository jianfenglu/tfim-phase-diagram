module
public import TFIMCKG.FieldCutPlanarDualRay
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
/-! A finite word of four directions records the simple dual path, with
exactly n distinct closed labels and at most n possible positive roots. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

inductive FieldGridStep
  | up | down | right | left
  deriving DecidableEq

instance : Fintype FieldGridStep where
  elems := {.up,.down,.right,.left}
  complete x := by cases x <;> simp

def fieldGridMove (z : FieldGridPoint) (m : FieldGridStep) : FieldGridPoint :=
  match m with
  | .up => (z.1,z.2+1)
  | .down => (z.1,z.2-1)
  | .right => (z.1+1,z.2)
  | .left => (z.1-1,z.2)

def fieldGridMoveEdge (z : FieldGridPoint) (m : FieldGridStep) : FieldGridDualEdge :=
  match m with
  | .up => (true,z)
  | .down => (true,(z.1,z.2-1))
  | .right => (false,z)
  | .left => (false,(z.1-1,z.2))

def fieldGridWordEnd (z : FieldGridPoint) : List FieldGridStep → FieldGridPoint
  | [] => z
  | m::W => fieldGridWordEnd (fieldGridMove z m) W

def fieldGridWordEdges (z : FieldGridPoint) : List FieldGridStep → List FieldGridDualEdge
  | [] => []
  | m::W => fieldGridMoveEdge z m :: fieldGridWordEdges (fieldGridMove z m) W

theorem fieldGridWordEdges_length (z : FieldGridPoint) (W : List FieldGridStep) :
    (fieldGridWordEdges z W).length = W.length := by
  induction W generalizing z with
  | nil => rfl
  | cons m W ih => simp [fieldGridWordEdges,ih]

theorem fieldGridWordEnd_x (z : FieldGridPoint) (W : List FieldGridStep) :
    z.1 - (fieldGridWordEnd z W).1 ≤ (W.length:ℤ) := by
  induction W generalizing z with
  | nil => simp [fieldGridWordEnd]
  | cons m W ih =>
    have h := ih (fieldGridMove z m)
    cases m <;> simp only [fieldGridWordEnd,fieldGridMove,List.length_cons,Nat.cast_add,Nat.cast_one] at h ⊢ <;> omega

def fieldDualGraph (B : Finset FieldGridDualEdge) : SimpleGraph FieldGridPoint where
  Adj x y := ∃ e∈B,
    (fieldDualSrc e=x ∧ fieldDualDst e=y) ∨ (fieldDualDst e=x ∧ fieldDualSrc e=y)
  symm := ⟨by
    rintro x y ⟨e,he,h⟩
    exact ⟨e,he,h.elim (fun ⟨a,b⟩ => Or.inr ⟨b,a⟩) (fun ⟨a,b⟩ => Or.inl ⟨b,a⟩)⟩⟩
  loopless := ⟨by
    rintro x ⟨e,he,h⟩
    exact fieldDualEndpoints_ne e (h.elim (fun ⟨a,b⟩=>a.trans b.symm)
      (fun ⟨a,b⟩=>b.trans a.symm))⟩

theorem fieldDualGraph_reach {B : Finset FieldGridDualEdge} {x y : FieldGridPoint}
    (h : fieldDualComponent B x = fieldDualComponent B y) :
    (fieldDualGraph B).Reachable x y := by
  have hh := Quotient.eq.mp h
  clear h
  change fkIntrinsicConnected fieldDualSrc fieldDualDst (fun e=>decide (e∈B)) x y at hh
  induction hh with
  | refl => exact ⟨.nil⟩
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  | rel u v huv =>
    obtain ⟨e,he,hs,hd⟩ := huv
    exact ⟨.cons ⟨e,of_decide_eq_true he,Or.inl ⟨hs,hd⟩⟩ .nil⟩

private theorem fieldGridStep_oriented {e : FieldGridDualEdge} {u v : FieldGridPoint}
    (h : (fieldDualSrc e=u ∧ fieldDualDst e=v) ∨ (fieldDualDst e=u ∧ fieldDualSrc e=v)) :
    ∃ m : FieldGridStep, fieldGridMove u m=v ∧ fieldGridMoveEdge u m=e := by
  rcases e with ⟨c,x,y⟩
  rcases h with ⟨hs,hd⟩|⟨hs,hd⟩ <;> subst u v
  · cases c
    · exact ⟨.right,rfl,rfl⟩
    · exact ⟨.up,rfl,rfl⟩
  · cases c
    · refine ⟨.left,?_,?_⟩ <;> simp [fieldGridMove,fieldGridMoveEdge,fieldDualSrc,fieldDualDst]
    · refine ⟨.down,?_,?_⟩ <;> simp [fieldGridMove,fieldGridMoveEdge,fieldDualSrc,fieldDualDst]

def fieldGridSymEdge (e : FieldGridDualEdge) : Sym2 FieldGridPoint :=
  s(fieldDualSrc e,fieldDualDst e)

theorem fieldDualGraph_word {B : Finset FieldGridDualEdge} {x y : FieldGridPoint}
    (p : (fieldDualGraph B).Walk x y) :
    ∃ W : List FieldGridStep, fieldGridWordEnd x W=y ∧ W.length=p.length ∧
      (∀ e ∈ fieldGridWordEdges x W, e∈B) ∧
      (fieldGridWordEdges x W).map fieldGridSymEdge=p.edges := by
  induction p with
  | nil => exact ⟨[],rfl,rfl,by simp [fieldGridWordEdges],rfl⟩
  | @cons u v w h p ih =>
    have h' : ∃ e∈B, (fieldDualSrc e=u ∧ fieldDualDst e=v) ∨
      (fieldDualDst e=u ∧ fieldDualSrc e=v) := h
    obtain ⟨e,he,hd⟩ := h'
    obtain ⟨m,hm,heq⟩ := fieldGridStep_oriented hd
    obtain ⟨W,hend,hlen,hW,hS⟩ := ih
    refine ⟨m::W,?_,?_,?_,?_⟩
    · simpa only [fieldGridWordEnd,hm] using hend
    · simpa only [List.length_cons,SimpleGraph.Walk.length_cons] using congrArg Nat.succ hlen
    · intro f hf
      simp only [fieldGridWordEdges,hm,heq,List.mem_cons] at hf
      rcases hf with rfl|hf
      · exact he
      · exact hW _ hf
    · simp only [fieldGridWordEdges,hm,heq,List.map_cons,hS,SimpleGraph.Walk.edges_cons]
      congr 1
      rcases hd with ⟨a,b⟩|⟨a,b⟩
      · change fieldGridSymEdge e = s(u,v)
        rw [fieldGridSymEdge,a,b]
      · change fieldGridSymEdge e = s(u,v)
        rw [fieldGridSymEdge,b,a,Sym2.eq_swap]

/-- An explicit, countable dual path index suffices for Peierls. It
does not assert that an arbitrary realization has a simple circuit. -/
theorem fieldDualBoundary_has_word {P : Finset FieldGridPoint}
    (h0 : ((0,0):FieldGridPoint)∈P) (N : ℕ)
    (hN : ∀ j : ℕ, N≤j → ((j:ℤ),0)∉P) :
    ∃ (n : ℕ) (i : Fin n) (w : Fin n → FieldGridStep),
      let P₀ := ((i.val:ℤ),-1)
      let W := fieldGridWordEdges P₀ (List.ofFn w)
      W.Nodup ∧ W.toFinset ⊆ fieldDualBoundary P := by
  obtain ⟨a,b,ha,hb,he,he',hcomp⟩ := fieldDualBoundary_opposite_rays h0 N hN
  obtain ⟨p⟩ := fieldDualGraph_reach hcomp
  let p' := p.toPath
  obtain ⟨W,hend,hlen,hW,hS⟩ := fieldDualGraph_word p'.val
  have hdist := fieldGridWordEnd_x (a,-1) W
  rw [hend] at hdist
  have hn : a.toNat < W.length := by
    have hcast := Int.toNat_of_nonneg ha
    simp only [Prod.fst] at hdist
    omega
  let i : Fin W.length := ⟨a.toNat,hn⟩
  have hi : ((i.val:ℤ),-1) = (a,-1) := Prod.ext (Int.toNat_of_nonneg ha) rfl
  have hNod : (fieldGridWordEdges (a,-1) W).Nodup := by
    apply List.Nodup.of_map _ (f:=fieldGridSymEdge)
    rw [hS]
    exact p'.isTrail.edges_nodup
  refine ⟨W.length,i,W.get,?_⟩
  rw [List.ofFn_get,hi]
  exact ⟨hNod,fun x hx => hW x (List.mem_toFinset.mp hx)⟩

end TFIMCKG
