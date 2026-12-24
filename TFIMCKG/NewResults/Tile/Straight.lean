module

public import TFIMCKG.NewResults.Tile.BarEdges

/-!
# The straight ring contains the free-width cylinder

Appendix J.6.2, p. 130, L5186 and J.8.1, pp. 134–135, L5283.
Keep the central vertical bars with all their time levels and all four
sets of joint bonds. Every active cylinder interaction has the same
strength and the same two endpoints in the ring up to orientation.
The extra horizontal labels at the free sides have weight zero.
-/

public section
namespace TFIMCKG

variable (a b M : ℕ)

theorem plusSite_bar (i : Fin b) (j : Fin (a+b+a)) : plusSite a b (plusIndex a b i, j) := by
  left
  change a ≤ a + i.val ∧ a + i.val < a + b
  omega

theorem plusSpatialCoupling_bar_horizontal (K : ℝ) (i : Fin b) (j : Fin (a+b+a))
    (hi : i.val + 1 < b) :
    plusSpatialCoupling a b K (.inl (plusIndex a b i, j)) = K := by
  obtain ⟨hl, hs⟩ := plusIndex_step a i hi
  rw [plusSpatialCoupling, ite_eq_left ?_, cylinderCoupling, axialCoupling, ite_eq_right hl.ne]
  refine ⟨plusSite_bar a b i j, ?_⟩
  rw [cylinderDst, hs]
  exact plusSite_bar a b _ j

theorem plusSpatialCoupling_bar_vertical (K : ℝ) (i : Fin b) (j : Fin (a+b+a))
    (hj : j.val + 1 ≠ a+b+a) :
    plusSpatialCoupling a b K (.inr (plusIndex a b i, j)) = K := by
  rw [plusSpatialCoupling, ite_eq_left ?_, cylinderCoupling, axialCoupling, ite_eq_right hj]
  exact ⟨plusSite_bar a b i j, plusSite_bar a b i (finRotate _ j)⟩

/-- The tile and joint weights dominate the cylinder weights label by label.
Only the zero-weight wrap of the free width needs a nonnegativity bound. -/
theorem straightEdge_coupling {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g)
    (e : GraphFKEdge (CylinderVertex b (4*(a+b+a))) (CylinderEdge b (4*(a+b+a))) M) :
    graphFKCoupling M (cylinderCoupling K 0 K) g e ≤
      FourTiles.coupling (plusTileCoupling a b M K g) (fun _ => K / (↑(M+1 : ℕ) : ℝ))
        (straightEdge a b M e) := by
  rcases e with ⟨⟨i, y⟩ | ⟨i, y⟩, t⟩ | v
  · obtain ⟨k, j, rfl⟩ := barRow_exists y
    rw [straightEdge_horizontal, FourTiles.coupling, graphFKCoupling, cylinderCoupling, axialCoupling]
    by_cases hi : i.val + 1 = b
    · rw [ite_eq_left hi, zero_div]
      exact plusTileCoupling_nonneg a b M hK hg _
    rw [ite_eq_right hi, plusTileCoupling, graphFKCoupling,
      plusSpatialCoupling_bar_horizontal a b K _ _ (barEdgeIndex_lt k i (by omega))]
  · obtain ⟨k, j, rfl⟩ := barRow_exists y
    rw [straightEdge_vertical, graphFKCoupling, cylinderCoupling, axialCoupling, ite_self]
    split
    · exact le_rfl
    next hj =>
      rw [FourTiles.coupling, plusTileCoupling, graphFKCoupling,
        plusSpatialCoupling_bar_vertical a b K _ _ hj]
  · exact le_rfl

variable [NeZero (a+b+a)]

/-- The reversed port index of one top is the index at the next bottom. -/
theorem straightVertex_top (k : Fin 4) (i : Fin b) (j : Fin (a+b+a)) (t : Fin (M+1))
    (hj : j.val + 1 = a+b+a) :
    plusTop a b M (barIndex (finRotate 4 k) i, t) =
      ((plusIndex a b (barIndex k i), j), t) := by
  have hl : (0 : Fin (a+b+a)).rev = j := by
    rw [Fin.ext_iff, Fin.val_rev, Fin.val_zero]
    omega
  simp only [plusTop, barIndex_next, ← plusIndex_rev, Fin.rev_rev, hl]

/-- All nonzero labels map to the specified pair of vertices. The two
orders account for the reversal of horizontal edges in odd copies. -/
theorem straightEdge_endpoints (K g : ℝ)
    (e : GraphFKEdge (CylinderVertex b (4*(a+b+a))) (CylinderEdge b (4*(a+b+a))) M)
    (he : graphFKCoupling M (cylinderCoupling K 0 K) g e ≠ 0) :
    (FourTiles.src (graphFKSrc cylinderSrc) (plusTop a b M) (straightEdge a b M e) =
        straightVertex a b M (graphFKSrc cylinderSrc e) ∧
      FourTiles.dst (graphFKDst cylinderDst) (plusBottom a b M) (straightEdge a b M e) =
        straightVertex a b M (graphFKDst cylinderDst e)) ∨
    (FourTiles.src (graphFKSrc cylinderSrc) (plusTop a b M) (straightEdge a b M e) =
        straightVertex a b M (graphFKDst cylinderDst e) ∧
      FourTiles.dst (graphFKDst cylinderDst) (plusBottom a b M) (straightEdge a b M e) =
        straightVertex a b M (graphFKSrc cylinderSrc e)) := by
  rcases e with ⟨⟨i, y⟩ | ⟨i, y⟩, t⟩ | ⟨v, t⟩
  · obtain ⟨k, j, rfl⟩ := barRow_exists y
    have hi : i.val + 1 < b := by
      by_contra! hn
      have hh : i.val + 1 = b := by omega
      exact he (by rw [graphFKCoupling, cylinderCoupling, axialCoupling, ite_eq_left hh, zero_div])
    have hs := (plusIndex_step a _ (barEdgeIndex_lt k i hi)).2
    simp only [straightEdge_horizontal, FourTiles.src, FourTiles.dst, graphFKSrc, graphFKDst,
      cylinderSrc, Sum.elim_inl, id_eq, cylinderDst, straightVertex_apply, hs]
    rcases barEdgeIndex_endpoints k i with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left
      rw [hy, hx]
      exact ⟨rfl, rfl⟩
    · right
      rw [hy, hx]
      exact ⟨rfl, rfl⟩
  · obtain ⟨k, j, rfl⟩ := barRow_exists y
    left
    rw [straightEdge_vertical]
    by_cases hj : j.val + 1 = a+b+a
    · simp only [ite_eq_left hj, FourTiles.src, FourTiles.dst, graphFKSrc, graphFKDst,
        cylinderSrc, Sum.elim_inr, id_eq, cylinderDst, barRow_joint k j hj, straightVertex_apply,
        straightVertex_top a b M k i j t hj, plusBottom, and_self]
    · simp only [ite_eq_right hj, FourTiles.src, FourTiles.dst, graphFKSrc, graphFKDst,
        cylinderSrc, Sum.elim_inr, id_eq, cylinderDst, barRow_next k j (by omega),
        straightVertex_apply, and_self]
  · exact Or.inl ⟨rfl, rfl⟩

/-- The four straight tiles contain a cylinder of width `b` and height
`4 * (a+b+a)`. Its transverse seam agrees with the final joint. -/
theorem straightCylinder_embedding {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g) :
    ∃ (f : GraphFKVertex (CylinderVertex b (4*(a+b+a))) M ↪
          Fin 4 × GraphFKVertex (CylinderVertex (a+b+a) (a+b+a)) M)
      (e : GraphFKEdge (CylinderVertex b (4*(a+b+a))) (CylinderEdge b (4*(a+b+a))) M ↪
          FourEdges (GraphFKEdge (CylinderVertex (a+b+a) (a+b+a))
            (CylinderEdge (a+b+a) (a+b+a)) M) (Fin b × Fin (M+1))),
      (∀ i, graphFKCoupling M (cylinderCoupling K 0 K) g i ≤
        FourTiles.coupling (plusTileCoupling a b M K g) (fun _ => K / (↑(M+1 : ℕ) : ℝ)) (e i)) ∧
      ∀ i, graphFKCoupling M (cylinderCoupling K 0 K) g i ≠ 0 →
        transverseSwap b (4*(a+b+a)) M i = FourTiles.swap 3 (e i) ∧
        ((FourTiles.src (graphFKSrc cylinderSrc) (plusTop a b M) (e i) =
            f (graphFKSrc cylinderSrc i) ∧
          FourTiles.dst (graphFKDst cylinderDst) (plusBottom a b M) (e i) =
            f (graphFKDst cylinderDst i)) ∨
        (FourTiles.src (graphFKSrc cylinderSrc) (plusTop a b M) (e i) =
            f (graphFKDst cylinderDst i) ∧
          FourTiles.dst (graphFKDst cylinderDst) (plusBottom a b M) (e i) =
            f (graphFKSrc cylinderSrc i))) :=
  ⟨straightVertex a b M, straightEdge a b M, straightEdge_coupling a b M hK hg,
    fun i hi => ⟨transverseSwap_straightEdge a b M i, straightEdge_endpoints a b M K g i hi⟩⟩

end TFIMCKG
