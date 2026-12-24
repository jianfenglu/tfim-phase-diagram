module

public import TFIMCKG.NewResults.Tile.Bar
public import TFIMCKG.NewResults.Tile.Ring
public import TFIMCKG.NewResults.Transfer.Cycle

/-!
# Edge labels of the straight cylinder

Appendix J.6.2, p. 130, L5186 and J.8.1, pp. 134–135, L5283.
Each final vertical step in a copy is an ordinary joint edge. Horizontal
labels are reversed along with the bar, including labels of weight zero.
Temporal bonds stay on the corresponding rod.
-/

@[expose] public section
namespace TFIMCKG

variable (a b M : ℕ)

/-- Inject all labels of the free-width cylinder into the four-tile ring. -/
def straightEdge :
    GraphFKEdge (CylinderVertex b (4*(a+b+a))) (CylinderEdge b (4*(a+b+a))) M ↪
      FourEdges (GraphFKEdge (CylinderVertex (a+b+a) (a+b+a))
        (CylinderEdge (a+b+a) (a+b+a)) M) (Fin b × Fin (M+1)) where
  toFun e := match e with
    | .inl (.inl (i, y), t) =>
      let u := finProdFinEquiv.symm y
      .inl (u.1, .inl (.inl (plusIndex a b (barEdgeIndex u.1 i), u.2), t))
    | .inl (.inr (i, y), t) =>
      let u := finProdFinEquiv.symm y
      if u.2.val + 1 = a+b+a then .inr (u.1, (barIndex (finRotate 4 u.1) i, t))
      else .inl (u.1, .inl (.inr (plusIndex a b (barIndex u.1 i), u.2), t))
    | .inr v => .inl ((straightVertex a b M v).1, .inr (straightVertex a b M v).2)
  inj' := by
    rintro (⟨⟨i, y⟩ | ⟨i, y⟩, t⟩ | ⟨⟨i, y⟩, t⟩)
      (⟨⟨i', y'⟩ | ⟨i', y'⟩, t'⟩ | ⟨⟨i', y'⟩, t'⟩) he
    all_goals
      obtain ⟨k, j, rfl⟩ := barRow_exists y
      obtain ⟨l, p, rfl⟩ := barRow_exists y'
      simp only [Equiv.symm_apply_apply, straightVertex_apply] at he
      try split_ifs at he
    all_goals
      simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
        and_false] at he
    · obtain ⟨rfl, ⟨⟨hi, rfl⟩, rfl⟩⟩ := he
      rw [barEdgeIndex_injective _ (plusIndex_injective a b hi)]
    · obtain ⟨rfl, ⟨hi, rfl⟩⟩ := he
      have hj : j = p := Fin.ext (by omega)
      rw [hj, barIndex_injective _ hi]
    · obtain ⟨rfl, ⟨⟨hi, rfl⟩, rfl⟩⟩ := he
      rw [barIndex_injective _ (plusIndex_injective a b hi)]
    · obtain ⟨rfl, ⟨⟨hi, rfl⟩, rfl⟩⟩ := he
      rw [barIndex_injective _ (plusIndex_injective a b hi)]

theorem straightEdge_horizontal (k : Fin 4) (i : Fin b) (j : Fin (a+b+a)) (t : Fin (M+1)) :
    straightEdge a b M (.inl (.inl (i, finProdFinEquiv (k, j)), t)) =
      .inl (k, .inl (.inl (plusIndex a b (barEdgeIndex k i), j), t)) := by
  simp only [straightEdge, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]

theorem straightEdge_vertical (k : Fin 4) (i : Fin b) (j : Fin (a+b+a)) (t : Fin (M+1)) :
    straightEdge a b M (.inl (.inr (i, finProdFinEquiv (k, j)), t)) =
      if j.val + 1 = a+b+a then .inr (k, (barIndex (finRotate 4 k) i, t))
      else .inl (k, .inl (.inr (plusIndex a b (barIndex k i), j), t)) := by
  simp only [straightEdge, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]

theorem straightEdge_time (v : GraphFKVertex (CylinderVertex b (4*(a+b+a))) M) :
    straightEdge a b M (.inr v) =
      .inl ((straightVertex a b M v).1, .inr (straightVertex a b M v).2) := rfl

/-- Exactly the final seam of the long cylinder maps to joint three. -/
theorem transverseSwap_straightEdge
    (e : GraphFKEdge (CylinderVertex b (4*(a+b+a))) (CylinderEdge b (4*(a+b+a))) M) :
    transverseSwap b (4*(a+b+a)) M e = FourTiles.swap 3 (straightEdge a b M e) := by
  rcases e with ⟨⟨i, y⟩ | ⟨i, y⟩, t⟩ | v
  · rfl
  · obtain ⟨k, j, rfl⟩ := barRow_exists y
    rw [straightEdge_vertical]
    by_cases hj : j.val + 1 = a+b+a <;>
      simp only [transverseSwap, barRow_last, hj, and_true, and_false, ↓reduceIte,
        FourTiles.swap, decide_false]
  · rfl

end TFIMCKG
