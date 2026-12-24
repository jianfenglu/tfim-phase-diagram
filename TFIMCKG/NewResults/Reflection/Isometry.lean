module

public import TFIMCKG.NewResults.Load.Shifts

/-!
# Width isometries of the periodic mesh

Appendix J.3.1, p. 122, L4961–4964. The spatial map on rods acts at
every time. The mesh labels each horizontal edge by its forward start,
so under reflection we use the image of its old destination as new start.
All permutations act on labels, including parallel edges and loops.
-/

@[expose] public noncomputable section
namespace TFIMCKG

variable {w h M : ℕ} [NeZero w] (z : Bool × Fin w)

/-- Shift the spatial rod and keep its time coordinate. -/
def shiftMeshVertex (h M : ℕ) : Equiv.Perm (GraphFKVertex (CylinderVertex w h) M) :=
  (shiftRod z).prodCongr (Equiv.refl _)

@[simp] theorem shiftMeshVertex_apply (x : CylinderVertex w h) (t : Fin (M+1)) :
    shiftMeshVertex z h M (x,t) = (shiftRod z x,t) := rfl

/-- Relabel forward mesh bonds, reversing horizontal ones under reflection. -/
def shiftMeshEdge (h M : ℕ) :
    Equiv.Perm (GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M) :=
  let next : Equiv.Perm (CylinderVertex w h) :=
    if z.1 then (finRotate w).prodCongr (Equiv.refl _) else Equiv.refl _
  let spatial := (next.trans (shiftRod z)).sumCongr (shiftRod z (h := h))
  (spatial.prodCongr (Equiv.refl _)).sumCongr (shiftMeshVertex z h M)

@[simp] theorem shiftMeshEdge_horizontal (x : CylinderVertex w h) (t : Fin (M+1)) :
    shiftMeshEdge z h M (.inl (.inl x,t)) =
      .inl (.inl (shiftRod z (if z.1 then (finRotate w x.1,x.2) else x)),t) := by
  rcases x with ⟨i,j⟩
  cases hz : z.1 <;> simp [shiftMeshEdge, hz]

@[simp] theorem shiftMeshEdge_vertical (x : CylinderVertex w h) (t : Fin (M+1)) :
    shiftMeshEdge z h M (.inl (.inr x,t)) = .inl (.inr (shiftRod z x),t) := rfl

@[simp] theorem shiftMeshEdge_temporal (x : CylinderVertex w h) (t : Fin (M+1)) :
    shiftMeshEdge z h M (.inr (x,t)) = .inr (shiftRod z x,t) := rfl

/-- Transport a parity graph or one component mask along the edge permutation. -/
def shiftShape (h M : ℕ) : Equiv.Perm (CylinderShape w h M) :=
  (shiftMeshEdge z h M).arrowCongr (Equiv.refl _)

theorem shiftShape_apply (P : CylinderShape w h M)
    (e : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M) :
    shiftShape z h M P e = P ((shiftMeshEdge z h M).symm e) := rfl

@[simp] theorem shiftShape_shiftMeshEdge (P : CylinderShape w h M)
    (e : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M) :
    shiftShape z h M P (shiftMeshEdge z h M e) = P e := by
  rw [shiftShape_apply, Equiv.symm_apply_apply]

/-- Both endpoints are shifted, in the original order or in reverse order. -/
theorem shiftMeshEdge_endpoints
    (e : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M) :
    (graphFKSrc cylinderSrc (shiftMeshEdge z h M e) =
        shiftMeshVertex z h M (graphFKSrc cylinderSrc e) ∧
      graphFKDst cylinderDst (shiftMeshEdge z h M e) =
        shiftMeshVertex z h M (graphFKDst cylinderDst e)) ∨
    (graphFKSrc cylinderSrc (shiftMeshEdge z h M e) =
        shiftMeshVertex z h M (graphFKDst cylinderDst e) ∧
      graphFKDst cylinderDst (shiftMeshEdge z h M e) =
        shiftMeshVertex z h M (graphFKSrc cylinderSrc e)) := by
  rcases e with ⟨⟨i,j⟩ | ⟨i,j⟩, t⟩ | ⟨x,t⟩
  · cases hz : z.1
    · left
      simp [hz, graphFKSrc, graphFKDst, cylinderSrc, cylinderDst, shiftRod_apply]
      abel
    · right
      simp [hz, graphFKSrc, graphFKDst, cylinderSrc, cylinderDst, shiftRod_apply]
      abel
  · left
    simp [graphFKSrc, graphFKDst, cylinderSrc, cylinderDst, shiftRod_apply]
  · exact Or.inl ⟨rfl, rfl⟩

@[simp] theorem graphFKCoupling_shiftMeshEdge (K g : ℝ)
    (e : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M) :
    graphFKCoupling M (cylinderCoupling K K K) g (shiftMeshEdge z h M e) =
      graphFKCoupling M (cylinderCoupling K K K) g e := by
  rcases e with ⟨x | x, t⟩ | ⟨x,t⟩ <;>
    simp [graphFKCoupling, cylinderCoupling, axialCoupling, shiftRod_apply]

@[simp] theorem transverseSwap_shiftMeshEdge
    (e : GraphFKEdge (CylinderVertex w h) (CylinderEdge w h) M) :
    transverseSwap w h M (shiftMeshEdge z h M e) = transverseSwap w h M e := by
  rcases e with ⟨x | x, t⟩ | ⟨x,t⟩ <;> simp [transverseSwap, shiftRod_apply]

@[simp] theorem seamCharge_shiftShape (P : CylinderShape w h M) :
    seamCharge (shiftShape z h M P) (transverseSwap w h M) =
      seamCharge P (transverseSwap w h M) := by
  symm
  unfold seamCharge
  refine Fintype.sum_equiv (shiftMeshEdge z h M) _ _ fun e => ?_
  rw [shiftShape_shiftMeshEdge, transverseSwap_shiftMeshEdge]

/-- Occupied mesh vertices are transported by the same isometry. -/
@[simp] theorem mem_shapeVertices_shiftShape (P : CylinderShape w h M)
    (v : GraphFKVertex (CylinderVertex w h) M) :
    shiftMeshVertex z h M v ∈ shapeVertices (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (shiftShape z h M P) ↔
      v ∈ shapeVertices (graphFKSrc cylinderSrc) (graphFKDst cylinderDst) P := by
  simp only [shapeVertices, Set.mem_ofPred_eq]
  symm
  refine (shiftMeshEdge z h M).exists_congr fun e => ?_
  rw [shiftShape_shiftMeshEdge]
  rcases shiftMeshEdge_endpoints z e with ⟨hs,hd⟩ | ⟨hs,hd⟩
  · rw [hs, hd, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
  · rw [hs, hd, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq, or_comm]

@[simp] theorem visitsRod_shiftShape (x : CylinderVertex w h) (P : CylinderShape w h M) :
    visitsRod (shiftRod z x) (shiftShape z h M P) ↔ visitsRod x P :=
  exists_congr fun t => mem_shapeVertices_shiftShape z P (x,t)

end TFIMCKG
