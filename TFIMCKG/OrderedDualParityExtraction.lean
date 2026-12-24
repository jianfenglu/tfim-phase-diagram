module
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! A dual cut graph with exactly two odd vertices has a simple
closed contour between those boundary vertices. No planarity
theorem or generic topological crossing is assumed here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedDual_path_of_two_odd {V : Type*} [Fintype V] (G : SimpleGraph V)
    (top bot : V) (hTop : Odd (G.degree top))
    (hOdd : ∀ v, Odd (G.degree v) → v=top ∨ v=bot) :
    ∃ p : G.Walk top bot, p.IsPath := by
  let W : Set V := {v | G.Reachable top v}
  let a : W := ⟨top,SimpleGraph.Reachable.refl _⟩
  let H := G.induce W
  have hD (v : W) : H.degree v=G.degree v.val := by
    apply SimpleGraph.degree_induce_of_neighborSet_subset
    intro u hu
    have hAdj : G.Adj v.val u := hu
    exact v.property.trans hAdj.reachable
  have ha : Odd (H.degree a) := by rw [hD]; exact hTop
  obtain ⟨b,hbNe,hbOdd⟩ := H.exists_ne_odd_degree_of_exists_odd_degree a ha
  have hbNe' : b.val≠top := by
    intro h
    exact hbNe (Subtype.ext h)
  have hb : b.val=bot := (hOdd b.val (hD b ▸ hbOdd)).resolve_left hbNe'
  have hReach : G.Reachable top bot := hb ▸ b.property
  exact hReach.exists_isPath

end TFIMCKG
