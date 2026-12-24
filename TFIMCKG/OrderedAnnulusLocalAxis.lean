module
public import TFIMCKG.OrderedAnnulusLocalStraight

/-! Finite-energy residual links between concrete seam vertices.
They are the horizontal and vertical boundary cases of one
actual rectangular junction, with the same untouched FK law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

local instance (priority := high) orderedAnnulusAxisLocalDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

theorem orderedAnnulusAxisConnector_local {j w n h M x y : ℕ}
    {G : Type*} [Fintype G] (hx₀ : 0 < x) (hy₀ : 0 < y)
    (hx : x+n < 2*j) (hy : y+h < w) (hw : w ≤ j)
    (hx' : x+n ≤ 2*j) (hy' : y+h ≤ 2*j)
    (q : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (s d : G → OrderedSquareMeshVertex j M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d) (orderedAnnulusRectStrength (2*j) (2*j) M K g J)) b)
    (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (hZ : ∀ X Y : ℕ, x ≤ X → X ≤ x+n → y ≤ Y → Y ≤ y+h →
      Z (orderedAnnulusFaceSite j q X Y)) :
    let R := orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q
    let t := orderedRectTranslateMeshSites M hx' hy'
    Real.exp (-2*g*(Fintype.card (OrderedRectSite n h):ℝ)) *
      (1-Real.exp (-K))^Fintype.card (OrderedRectBond n h) ≤
    orderedFKWeightedEvent
      (fun a => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusRectStrength (2*j) (2*j) M K g J) (a,b))
      (fun a => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusLocalMask w Z a) (R (t ((0,0),0))) (R (t ((Fin.last n,Fin.last h),0)))) := by
  exact (orderedRectCorner_free_rate (n:=n) (h:=h) (M:=M) K g hK hg).trans
    (orderedAnnulusRotatedPatch_local_rate hx₀ hy₀ hx hy hw hx' hy' q K g hK hg s d J hJ b hb
      ((0,0),0) ((Fin.last n,Fin.last h),0) Z (by
        intro u
        apply hZ
        · omega
        · have hu := u.1.isLt
          omega
        · omega
        · have hu := u.2.isLt
          omega))

end TFIMCKG
