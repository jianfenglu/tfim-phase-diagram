module

public import TFIMCKG.NewResults.Annulus.Quadrant
public import TFIMCKG.NewResults.Annulus.Model

/-!
# The full mesh placement of the four elbows

Appendix J.6.2, p. 130, L5184, and J.8.1, pp. 134–135, L5283.
Every active label is sent to a physical bond. The embedding preserves
the initial time of a temporal label even on meshes with one or two
time levels. On all active labels the marked joint agrees with the
spatial radial cut.
-/

@[expose] public section
namespace TFIMCKG

variable (a b M : ℕ) {w n : ℕ} [NeZero w] [NeZero n] (z : CylinderVertex w n)

/-- Place active mesh edges by the quadrant maps, extending the formula
to the unused labels of the ambient squares. -/
def elbowEdge : ElbowEdge a b M → CylinderMeshEdge w n M
  | .inl (j, .inl (e,t)) => .inl (elbowBond a b z j e,t)
  | .inl (j, .inr (v,t)) => .inr (elbowSite a b z j v,t)
  | .inr (j,i,t) => .inl (elbowJoin a b z j i,t)

theorem elbowEdge_time (j : Fin 4) (v : CylinderVertex (a+b+a) (a+b+a)) (t : Fin (M+1)) :
    elbowEdge a b M z (.inl (j, .inr (v,t))) = .inr (elbowSite a b z j v,t) := rfl

theorem elbowEdge_spatial (j : Fin 4) (e : CylinderEdge (a+b+a) (a+b+a)) (t : Fin (M+1)) :
    ∃ u, elbowEdge a b M z (.inl (j, .inl (e,t))) = .inl (u,t) :=
  ⟨elbowBond a b z j e,rfl⟩

theorem elbowEdge_joint (j : Fin 4) (i : Fin b) (t : Fin (M+1)) :
    ∃ u, elbowEdge a b M z (.inr (j,i,t)) = .inl (u,t) :=
  ⟨elbowJoin a b z j i,rfl⟩

variable [NeZero (a+b+a)] (hw : 4*(a+b+a)+4 ≤ w) (hn : 4*(a+b+a)+4 ≤ n)

/-- On the graph including all temporal bonds the marked spatial bonds are precisely the
images of the marked joint. Endpoint pairs allow a change of orientation. -/
theorem elbowEdge_endpoints_allTime (i : ElbowEdge a b M)
    (hi : elbowActive a b M i ∨ ∃ j v, i = .inl (j,.inr v)) :
    FourTiles.swap 3 i = spatialSeam (radialCut z) (elbowEdge a b M z i) ∧
    ((graphFKSrc cylinderSrc (elbowEdge a b M z i) =
        elbowVertex a b M z hw hn (elbowSrc a b M i) ∧
      graphFKDst cylinderDst (elbowEdge a b M z i) =
        elbowVertex a b M z hw hn (elbowDst a b M i)) ∨
    (graphFKSrc cylinderSrc (elbowEdge a b M z i) =
        elbowVertex a b M z hw hn (elbowDst a b M i) ∧
      graphFKDst cylinderDst (elbowEdge a b M z i) =
        elbowVertex a b M z hw hn (elbowSrc a b M i))) := by
  rcases i with ⟨j, ⟨e,t⟩ | ⟨v,t⟩⟩ | ⟨j,i,t⟩
  · have he : plusSpatialCoupling a b 1 e ≠ 0 := by
      rcases hi with hi | ⟨_,_,h⟩
      · exact hi
      · cases h
    refine ⟨(radialCut_elbowBond a b z hn j e he).symm, ?_⟩
    simp only [elbowEdge, elbowSrc, elbowDst, FourTiles.src, FourTiles.dst, graphFKSrc, graphFKDst,
      elbowVertex_apply, Prod.mk.injEq, and_true]
    exact elbowBond_endpoints a b z j e he
  · exact ⟨rfl, Or.inl ⟨rfl,rfl⟩⟩
  · refine ⟨(radialCut_elbowJoin a b z hw j i).symm, ?_⟩
    simp only [elbowEdge, elbowSrc, elbowDst, FourTiles.src, FourTiles.dst, graphFKSrc,
      graphFKDst, plusLeft, plusBottom, elbowVertex_apply, Prod.mk.injEq, and_true]
    exact elbowJoin_endpoints a b z j i

/-- Endpoint and seam comparison on the physical annulus. -/
theorem elbowEdge_endpoints (i : ElbowEdge a b M) (hi : elbowActive a b M i) :
    FourTiles.swap 3 i = spatialSeam (radialCut z) (elbowEdge a b M z i) ∧
    ((graphFKSrc cylinderSrc (elbowEdge a b M z i) =
        elbowVertex a b M z hw hn (elbowSrc a b M i) ∧
      graphFKDst cylinderDst (elbowEdge a b M z i) =
        elbowVertex a b M z hw hn (elbowDst a b M i)) ∨
    (graphFKSrc cylinderSrc (elbowEdge a b M z i) =
        elbowVertex a b M z hw hn (elbowDst a b M i) ∧
      graphFKDst cylinderDst (elbowEdge a b M z i) =
        elbowVertex a b M z hw hn (elbowSrc a b M i))) :=
  elbowEdge_endpoints_allTime a b M z hw hn i (Or.inl hi)

/-- Both rods of every supported label lie in the stated annulus. -/
theorem elbowEdge_mem (ha : 1 ≤ a) (hw : 4*(a+b+a)+4 ≤ w) (hn : 4*(a+b+a)+4 ≤ n)
    (i : ElbowEdge a b M) (hi : elbowActive a b M i) :
    (graphFKSrc cylinderSrc (elbowEdge a b M z i)).1 ∈ centeredBox z (a+b+a) \ centeredBox z a ∧
    (graphFKDst cylinderDst (elbowEdge a b M z i)).1 ∈ centeredBox z (a+b+a) \ centeredBox z a := by
  obtain ⟨hs,hd⟩ := elbowActive_sites a b M i hi
  have hu := elbowSite_mem a b z ha hw hn (elbowSrc a b M i).1 _ hs
  have hv := elbowSite_mem a b z ha hw hn (elbowDst a b M i).1 _ hd
  rcases (elbowEdge_endpoints a b M z hw hn i hi).2 with ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k]
  · exact ⟨hu,hv⟩
  · exact ⟨hv,hu⟩

end TFIMCKG
