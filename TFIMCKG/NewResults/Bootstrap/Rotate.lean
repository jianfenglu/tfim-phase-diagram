module

public import TFIMCKG.NewResults.Walls.Forward
public import TFIMCKG.NewResults.Slab.Pair
import TFIMCKG.FKGraphIsometry

/-!
# Spatial axes of a mesh link

Appendix I.4.1, p. 112, L4647. Exchanging axes carries every forward
bond to the corresponding forward bond and preserves the time labels.
On an isotropic square this lets us orient a link toward increasing
first coordinate.
-/

public section
namespace TFIMCKG

/-- Exchanging the spatial axes and the seam strengths together preserves
the two-point function for arbitrary pairs of space-time vertices. -/
theorem cylinderTwoPoint_swap {w h M : ℕ} (K g X Y : ℝ)
    (x y : CylinderVertex w h) (s t : Fin (M+1)) :
    disorderedIsingZeroTwoPoint (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K X Y) g) (x, s) (y, t) =
    disorderedIsingZeroTwoPoint (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
      (graphFKCoupling M (cylinderCoupling K Y X) g) (x.swap, s) (y.swap, t) := by
  let v := Equiv.prodComm (Fin w) (Fin h)
  let e := (Equiv.sumCongr v v).trans (Equiv.sumComm _ _)
  let a := Equiv.prodCongr v (Equiv.refl (Fin (M+1)))
  let b := Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin (M+1)))) a
  rw [disorderedZeroTwoPoint_eq_FK, disorderedZeroTwoPoint_eq_FK]
  refine fkFreeConnection_iso a b _ _ _ _ _ _ ?_ ?_ (x, s) (y, t)
  · rintro (⟨p | p, u⟩ | ⟨p, u⟩) <;> rfl
  · rintro (⟨p | p, u⟩ | ⟨p, u⟩) <;> exact Or.inl ⟨rfl, rfl⟩

/-- The axes and the order of the endpoints can be chosen once for all
meshes and couplings of the same square. -/
theorem exists_cylinderTwoPoint_oriented {L r : ℕ} (x y : CylinderVertex L L)
    (h : x.1.val + r = y.1.val ∨ y.1.val + r = x.1.val ∨
      x.2.val + r = y.2.val ∨ y.2.val + r = x.2.val) :
    ∃ u v : CylinderVertex L L, u.1.val + r = v.1.val ∧
      ∀ (M : ℕ) (K g : ℝ),
        disorderedIsingZeroTwoPoint (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
          (graphFKCoupling M (cylinderCoupling K K K) g) (x, 0) (y, 0) =
        disorderedIsingZeroTwoPoint (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
          (graphFKCoupling M (cylinderCoupling K K K) g) (u, 0) (v, 0) := by
  rcases h with h | h | h | h
  · exact ⟨x, y, h, fun _ _ _ => rfl⟩
  · exact ⟨y, x, h, fun _ _ _ => disorderedIsingZeroTwoPoint_comm _ _ _ _ _⟩
  · exact ⟨x.swap, y.swap, h, fun M K g => cylinderTwoPoint_swap (M := M) K g K K x y 0 0⟩
  · exact ⟨y.swap, x.swap, h, fun M K g =>
      (cylinderTwoPoint_swap (M := M) K g K K x y 0 0).trans
        (disorderedIsingZeroTwoPoint_comm _ _ _ _ _)⟩

end TFIMCKG
