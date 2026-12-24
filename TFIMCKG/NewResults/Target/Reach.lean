module

public import TFIMCKG.NewResults.Target.Base
public import TFIMCKG.NewResults.Tile.Switch
public import TFIMCKG.NewResults.Currents.Visits

/-!
# Physical and projected target contacts

Appendix J.7.5, L5262–5273. The projections remember only the site,
whereas a connection must involve actual space-time vertices in the
two sets. A full-rod flag supplies a connection between arbitrary
visits to the same rod.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

section General
variable {V E : Type} {s d : E → V} {Q U : E → Bool} {X Y : Set V} {x y : V}

/-- Keep any portion of a graph containing the component of the start. -/
theorem fkIntrinsicConnected_retain (hc : fkIntrinsicConnected s d U x y)
    (h : ∀ e, U e = true → fkIntrinsicConnected s d U x (s e) → Q e = true) :
    fkIntrinsicConnected s d Q x y := by
  let c (v) := decide (oddPart s d U x = oddPart s d U v ∧ oddPart s d Q x = oddPart s d Q v)
  have hu : fkColorCompatible s d U c := by
    intro e he
    by_cases ha : oddPart s d U x = oddPart s d U (s e)
    · simp only [c, oddPart_edge s d U he, oddPart_edge s d Q (h e he (Quotient.exact ha))]
    simp only [c, ← oddPart_edge s d U he, ha, false_and]
  have hy : c y = true := (fkIntrinsicConnected_color_eq hu hc).symm.trans
    (decide_eq_true ⟨rfl,rfl⟩)
  exact Quotient.exact (of_decide_eq_true hy).2

def reachesPort (s d : E → V) (X : Set V) (U : E → Bool) (x : V) :=
  ∃ u ∈ X, fkIntrinsicConnected s d U x u

theorem reachesPort.pre (h : reachesPort s d X U y) (hc : fkIntrinsicConnected s d U x y) :
    reachesPort s d X U x := by
  obtain ⟨u,hu,hc'⟩ := h
  exact ⟨u,hu,.trans _ _ _ hc hc'⟩

theorem reachesPort.join (h : reachesPort s d X U x) (h' : reachesPort s d Y U y)
    (hc : fkIntrinsicConnected s d U x y) : PortConnection s d X Y U := by
  obtain ⟨u,hu,hx⟩ := h
  obtain ⟨v,hv,hy⟩ := h'.pre hc
  exact ⟨u,hu,v,hv,.trans _ _ _ (.symm _ _ hx) hy⟩

theorem PortConnection.flip (h : PortConnection s d X Y U) : PortConnection s d Y X U := by
  obtain ⟨u,hu,v,hv,hc⟩ := h
  exact ⟨v,hv,u,hu,.symm _ _ hc⟩

end General

variable {R E : Type} {M : ℕ} (s d : E → R)
  (X Y : Set (GraphFKVertex R M)) (U : GraphFKEdge R E M → Bool)

def targetRods (X : Set (GraphFKVertex R M)) : Set R := Prod.fst '' X

/-- Two projected contacts along a single physical connection. -/
def projectedPair (a b : R) : Prop :=
  a ∈ targetRods X ∧ b ∈ targetRods Y ∧
    ∃ i j, fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) U (a,i) (b,j)

/-- Removal of fewer than m rods cannot hit every pair of endpoints.
This weaker condition already follows from the hitting number for paths. -/
def pairBudget (m : ℕ) : Prop :=
  ∀ D : Finset R, D.card < m → ∃ a b, projectedPair s d X Y U a b ∧ a ∉ D ∧ b ∉ D

theorem completeRod_connected {a : R} (h : ∀ t, U (.inr (a,t)) = true)
    (i j : Fin (M+1)) :
    fkIntrinsicConnected (graphFKSrc s) (graphFKDst d) U (a,i) (a,j) := by
  let c (v) := decide (oddPart (graphFKSrc s) (graphFKDst d) U (a,i) =
    oddPart (graphFKSrc s) (graphFKDst d) U v)
  have hc : fkColorCompatible (graphFKSrc s) (graphFKDst d) U c := by
    intro e he
    simp only [c,oddPart_edge _ _ _ he]
  have hv : allVertical {a} U := by
    intro b hb
    exact (Finset.mem_singleton.mp hb).symm ▸ h
  have he : c (a,i) = c (a,j) := hv.color_eq hc (x := (a,i)) (y := (a,j)) (by simp) rfl
  exact Quotient.exact (of_decide_eq_true (he.symm.trans (decide_eq_true rfl)))

variable {X Y U} {φ : R → Bool} {S : Set R} {a b : R}

theorem targetRods.reach_of_flag (ha : a ∈ targetRods X) (hs : a ∈ S) (hf : φ a = true)
    (i : Fin (M+1)) : reachesPort (graphFKSrc s) (graphFKDst d) X (U ⊔ saturated S φ) (a,i) := by
  obtain ⟨⟨u,j⟩,hu,rfl⟩ := ha
  refine ⟨(u,j),hu,completeRod_connected s d _ (fun t => ?_) i j⟩
  exact Bool.le_iff_imp.mp ((le_sup_right : saturated S φ ≤ U ⊔ saturated S φ) _)
    ((saturated_inr S φ u t).mpr ⟨hs,hf⟩)

theorem projectedPair.attach (h : projectedPair s d X Y U a b)
    (ha : φ a = true) (hb : φ b = true) :
    PortConnection (graphFKSrc s) (graphFKDst d) X Y
      (U ⊔ saturated (targetRods X ∪ targetRods Y) φ) := by
  obtain ⟨hx,hy,i,j,hc⟩ := h
  exact (targetRods.reach_of_flag s d hx (Or.inl hx) ha i).join
    (targetRods.reach_of_flag s d hy (Or.inr hy) hb j) (fkIntrinsicConnected_mono le_sup_left hc)

end TFIMCKG
