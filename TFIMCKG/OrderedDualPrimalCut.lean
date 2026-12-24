module
public import TFIMCKG.OrderedDualParityExtraction
public import TFIMCKG.OrderedDualCutParity

/-! The actual closed interface is the boundary of the vertices
reachable by measured open edges from the left side. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedPrimalReachColor {V : Type*} (G : SimpleGraph V)
    (Left : V → Prop) (x : V) : Bool :=
  decide (∃ a,Left a ∧ G.Reachable a x)

theorem orderedPrimalReachColor_left {V : Type*} (G : SimpleGraph V)
    (Left : V → Prop) (x : V) (hx : Left x) :
    orderedPrimalReachColor G Left x=true :=
  decide_eq_true ⟨x,hx,SimpleGraph.Reachable.refl x⟩

theorem orderedPrimalReachColor_right_closed {V : Type*} (G : SimpleGraph V)
    (Left Right : V → Prop) (x : V) (hx : Right x)
    (hNo : ¬∃ a b,Left a∧Right b∧G.Reachable a b) :
    orderedPrimalReachColor G Left x=false :=
  decide_eq_false (fun ⟨a,hL,hG⟩ => hNo ⟨a,x,hL,hx,hG⟩)

theorem orderedPrimalReachColor_open_invariant {V : Type*} (G : SimpleGraph V)
    (Left : V → Prop) {x y : V} (hxy : G.Adj x y) :
    orderedPrimalReachColor G Left x=orderedPrimalReachColor G Left y := by
  apply Bool.eq_iff_iff.mpr
  simp only [orderedPrimalReachColor,decide_eq_true_eq]
  constructor
  · rintro ⟨a,hL,hx⟩
    exact ⟨a,hL,hx.trans hxy.reachable⟩
  · rintro ⟨a,hL,hy⟩
    exact ⟨a,hL,hy.trans hxy.symm.reachable⟩

theorem orderedPrimalReachColor_cut_is_closed {V : Type*} (G : SimpleGraph V)
    (Left : V → Prop) {x y : V}
    (hCut : orderedPrimalReachColor G Left x≠orderedPrimalReachColor G Left y) :
    ¬G.Adj x y :=
  fun h => hCut (orderedPrimalReachColor_open_invariant G Left h)

end TFIMCKG
