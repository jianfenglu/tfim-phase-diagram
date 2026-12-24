module

public import TFIMCKG.OrderedFKContraction

/-! Deterministic compression of a marked time circle. Every time with a
bridge, a death, a ghost bond, or a queried endpoint is retained as a
marked phase. Unmarked intervening time bins are genuine connected
vertical intervals, never extra instantaneous bridges. -/

@[expose] public noncomputable section
namespace TFIMCKG

section Circle

variable {V E P : Type*}

/-- One cyclic phase for each marked time (including observation times). -/
abbrev MarkedEdge (V E P : Type*) := (E × P) ⊕ (V × P)

/-- Subdivision of the time circle before each marked time. A phase
consists of nonempty consecutive bins, with the marked bin last. -/
abbrev ExpandedTime (len : P → ℕ) := Σ t : P, Fin (len t+1)

abbrev ExpandedMarkedEdge (V E P : Type*) (len : P → ℕ) :=
  (E × P) ⊕ (V × ExpandedTime len)

def markedDst (dst : E → V) (next : P → P) : MarkedEdge V E P → V × P
  | .inl (e,t) => (dst e,t)
  | .inr (x,t) => (x,next t)

def markedSrc (src : E → V) : MarkedEdge V E P → V × P
  | .inl (e,t) => (src e,t)
  | .inr z => z

/-- Physical bridge marks and deaths on the outgoing temporal arc.
Ghost edges are simply bridge labels with the chosen ghost endpoint,
and an immortal ghost column is obtained by assigning no deaths there. -/
def markedOpen (bridge : E × P → Bool) (death : V × P → Bool) : MarkedEdge V E P → Bool
  | .inl z => bridge z
  | .inr z => !(death z)

/-- Successor along the expanded time circle, including the outgoing edge
at the last bin and the wraparound of the phase successor. -/
def expandedMarkedNext (len : P → ℕ) (next : P → P) (t : ExpandedTime len) :
    ExpandedTime len :=
  if h : t.2.val < len t.1 then
    ⟨t.1,⟨t.2.val+1,by omega⟩⟩
  else ⟨next t.1,0⟩

def expandedMarkedSrc (len : P → ℕ) (src : E → V) :
    ExpandedMarkedEdge V E P len → V × ExpandedTime len
  | .inl (e,t) => (src e,⟨t,Fin.last (len t)⟩)
  | .inr z => z

def expandedMarkedDst (len : P → ℕ) (dst : E → V) (next : P → P) :
    ExpandedMarkedEdge V E P len → V × ExpandedTime len
  | .inl (e,t) => (dst e,⟨t,Fin.last (len t)⟩)
  | .inr (x,t) => (x,expandedMarkedNext len next t)

def expandedMarkedOpen (len : P → ℕ) (bridge : E × P → Bool) (death : V × P → Bool) :
    ExpandedMarkedEdge V E P len → Bool
  | .inl z => bridge z
  | .inr (x,t) => if t.2.val < len t.1 then true else !(death (x,t.1))

def markedCollapse (len : P → ℕ) (z : V × ExpandedTime len) : V × P := (z.1,z.2.1)

private theorem expandedMarked_fiber (len : P → ℕ) (src dst : E → V) (next : P → P)
    (bridge : E × P → Bool) (death : V × P → Bool) (z w : V × ExpandedTime len)
    (hw : markedCollapse len z = markedCollapse len w) :
    fkIntrinsicConnected (expandedMarkedSrc len src) (expandedMarkedDst len dst next)
      (expandedMarkedOpen len bridge death) z w := by
  rcases z with ⟨x,t,i⟩
  rcases w with ⟨y,u,j⟩
  change (x,t) = (y,u) at hw
  cases Prod.mk.inj hw with
  | intro hxy htu =>
    subst y
    subst u
    have hreach (k : ℕ) (hk : k ≤ len t) :
        fkIntrinsicConnected (expandedMarkedSrc len src) (expandedMarkedDst len dst next)
          (expandedMarkedOpen len bridge death) (x,⟨t,0⟩) (x,⟨t,⟨k,by omega⟩⟩) := by
      induction k with
      | zero => exact Relation.EqvGen.refl _
      | succ k ih =>
        have hstep : fkIntrinsicConnected (expandedMarkedSrc len src) (expandedMarkedDst len dst next)
            (expandedMarkedOpen len bridge death)
            (x,⟨t,⟨k,by omega⟩⟩) (x,⟨t,⟨k+1,by omega⟩⟩) := by
          apply Relation.EqvGen.rel
          refine ⟨Sum.inr (x,⟨t,⟨k,by omega⟩⟩),?_,rfl,?_⟩
          · simp [expandedMarkedOpen, show k < len t by omega]
          · simp only [expandedMarkedDst,expandedMarkedNext,dite_eq_left (show k < len t by omega)]
        exact Relation.EqvGen.trans _ _ _ (ih (by omega)) hstep
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hreach i.val (by omega)))
      (hreach j.val (by omega))

private theorem expandedMarked_edge_projects (len : P → ℕ) (src dst : E → V) (next : P → P)
    (bridge : E × P → Bool) (death : V × P → Bool) (e : ExpandedMarkedEdge V E P len)
    (he : expandedMarkedOpen len bridge death e = true) :
    fkIntrinsicConnected (markedSrc src) (markedDst dst next) (markedOpen bridge death)
      (markedCollapse len (expandedMarkedSrc len src e))
      (markedCollapse len (expandedMarkedDst len dst next e)) := by
  rcases e with ⟨e,t⟩|⟨x,t,i⟩
  · exact Relation.EqvGen.rel _ _ ⟨.inl (e,t),he,rfl,rfl⟩
  · by_cases hi : i.val < len t
    · simp only [expandedMarkedSrc,expandedMarkedDst,expandedMarkedNext,markedCollapse,dite_eq_left hi]
      exact Relation.EqvGen.refl _
    · simp only [expandedMarkedSrc,expandedMarkedDst,expandedMarkedNext,markedCollapse,dite_eq_right hi]
      refine Relation.EqvGen.rel _ _ ⟨.inr (x,t),?_,rfl,rfl⟩
      simpa [expandedMarkedOpen,markedOpen,hi] using he

private theorem expandedMarked_edge_lifts (len : P → ℕ) (src dst : E → V) (next : P → P)
    (bridge : E × P → Bool) (death : V × P → Bool) (e : MarkedEdge V E P)
    (he : markedOpen bridge death e = true) :
    ∃ e' : ExpandedMarkedEdge V E P len, expandedMarkedOpen len bridge death e' = true ∧
      markedCollapse len (expandedMarkedSrc len src e') = markedSrc src e ∧
      markedCollapse len (expandedMarkedDst len dst next e') = markedDst dst next e := by
  rcases e with ⟨e,t⟩|⟨x,t⟩
  · exact ⟨.inl (e,t),he,rfl,rfl⟩
  · refine ⟨.inr (x,⟨t,Fin.last (len t)⟩),?_,rfl,?_⟩
    · simpa [expandedMarkedOpen,markedOpen] using he
    · simp [expandedMarkedDst,expandedMarkedNext,markedCollapse,markedDst]

/-- Genuine no-collision deterministic time subdivision correspondence.
Endpoints need not be at marked times: their centers are the phases
containing them, with no same-bin death or false positive wiring. -/
theorem fkExpandedMarkedConnected_iff (len : P → ℕ) (src dst : E → V) (next : P → P)
    (bridge : E × P → Bool) (death : V × P → Bool) {z w : V × ExpandedTime len} :
    fkIntrinsicConnected (expandedMarkedSrc len src) (expandedMarkedDst len dst next)
      (expandedMarkedOpen len bridge death) z w ↔
    fkIntrinsicConnected (markedSrc src) (markedDst dst next) (markedOpen bridge death)
      (markedCollapse len z) (markedCollapse len w) :=
  fkIntrinsicConnected_contract_iff _ _ _ _ _ _ _
    (fun ⟨x,t⟩ => ⟨(x,⟨t,0⟩),rfl⟩)
    (expandedMarked_fiber len src dst next bridge death)
    (expandedMarked_edge_projects len src dst next bridge death)
    (expandedMarked_edge_lifts len src dst next bridge death)

/-- The full cluster factor is unchanged, including at phases with a
death at the periodic seam. -/
theorem fkExpandedMarkedClusterCount (len : P → ℕ) (src dst : E → V) (next : P → P)
    (bridge : E × P → Bool) (death : V × P → Bool) :
    Nat.card (Quotient (fkClusterSetoid (expandedMarkedSrc len src) (expandedMarkedDst len dst next)
      (expandedMarkedOpen len bridge death))) =
      Nat.card (Quotient (fkClusterSetoid (markedSrc src) (markedDst dst next) (markedOpen bridge death))) :=
  fkClusterCount_contract _ _ _ _ _ _ _
    (fun ⟨x,t⟩ => ⟨(x,⟨t,0⟩),rfl⟩)
    (expandedMarked_fiber len src dst next bridge death)
    (expandedMarked_edge_projects len src dst next bridge death)
    (expandedMarked_edge_lifts len src dst next bridge death)

end Circle
end TFIMCKG
