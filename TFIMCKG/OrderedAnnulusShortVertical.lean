module
public import TFIMCKG.OrderedAnnulusShortRoute

/-! Genuine inward vertical residual links between two mesh seam
depths at the same physical noncorner face offset. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

local instance (priority := high) orderedAnnulusShortVertDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

theorem orderedAnnulusLineRate_vertical {K g : ℝ} (n : ℕ) :
    Real.exp (-2*g*(Fintype.card (OrderedRectSite 0 n):ℝ)) *
        (1-Real.exp (-K))^Fintype.card (OrderedRectBond 0 n) = orderedAnnulusLineRate K g n := by
  simp [OrderedRectSite,OrderedRectBond,orderedAnnulusLineRate]

/-- Exact conditional rate of a bounded residual vertical link.
Its length may be zero, and traversal in either direction is allowed. -/
theorem orderedAnnulusShortVertical_rate {j w M a b x D : ℕ}
    {G : Type*} [Fintype G] (ha₀ : 0 < a) (hb₀ : 0 < b)
    (ha₁ : a < w) (hb₁ : b < w) (hx₀ : 0 < x) (hx₁ : x < 2*j) (hw : w ≤ j)
    (hDa : a ≤ b+D) (hDb : b ≤ a+D) (q : ℕ)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (s d : G → OrderedSquareMeshVertex j M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (ext : G → Bool)
    (hExt : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d) (orderedAnnulusRectStrength (2*j) (2*j) M K g J)) ext) :
    orderedAnnulusLineRate K g D ≤
    orderedFKWeightedEvent
      (fun z => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusRectStrength (2*j) (2*j) M K g J) (z,ext))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusMeshMask w a') (orderedAnnulusSeamPoint j M q x a) (orderedAnnulusSeamPoint j M q x b)) := by
  let y := min a b
  let n := max a b-y
  have hy₀ : 0 < y := by dsimp [y]; omega
  have hy₁ : y+n < w := by dsimp [y,n]; omega
  have hx' : x+0 ≤ 2*j := by omega
  have hy' : y+n ≤ 2*j := by omega
  have hD : n ≤ D := by dsimp [y,n]; omega
  have h := orderedAnnulusAxisConnector_supported (n:=0) (h:=n) (x:=x) (y:=y)
    hx₀ hy₀ (by omega) hy₁ hw hx' hy' q K g hK hg s d J hJ ext hExt
  dsimp only at h
  rw [orderedAnnulusLineRate_vertical,orderedAnnulusSeamPoint_translation,
    orderedAnnulusSeamPoint_translation] at h
  have h' := (orderedAnnulusLineRate_antitone hK hg.le hD).trans h
  have hmin : y+((0,0):OrderedRectSite 0 n).2.val = min a b := by simp [y]
  have hmax : y+((Fin.last 0,Fin.last n):OrderedRectSite 0 n).2.val = max a b := by
    simp [y,n]
  have h0 : x+((0,0):OrderedRectSite 0 n).1.val = x := by simp
  have h1 : x+((Fin.last 0,Fin.last n):OrderedRectSite 0 n).1.val = x := by simp
  rw [hmax,hmin,h0,h1] at h'
  by_cases hab : a ≤ b
  · simpa [min_eq_left hab,max_eq_right hab] using h'
  · have hba : b ≤ a := by omega
    rw [min_eq_right hba,max_eq_left hba] at h'
    have he (a' : OrderedSquareMeshEdge j M → Bool) :
        fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
          (orderedAnnulusMeshMask w a') (orderedAnnulusSeamPoint j M q x b)
          (orderedAnnulusSeamPoint j M q x a) =
        fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
          (orderedAnnulusMeshMask w a') (orderedAnnulusSeamPoint j M q x a)
          (orderedAnnulusSeamPoint j M q x b) :=
      propext ⟨fun h => Relation.EqvGen.symm _ _ h,fun h => Relation.EqvGen.symm _ _ h⟩
    simpa only [he] using h'

end TFIMCKG
