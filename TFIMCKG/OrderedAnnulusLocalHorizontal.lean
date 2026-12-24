module
public import TFIMCKG.OrderedAnnulusLocalAxis
public import TFIMCKG.OrderedAnnulusShortHorizontal

/-! A finite-energy horizontal residual retained in a common local mask. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

local instance (priority := high) orderedAnnulusShortHorizontalLocalDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

theorem orderedAnnulusShortHorizontal_local {j w M a b y D : ℕ}
    {G : Type*} [Fintype G] (ha₀ : 0 < a) (hb₀ : 0 < b)
    (ha₁ : a < 2*j) (hb₁ : b < 2*j) (hy₀ : 0 < y) (hy₁ : y < w) (hw : w ≤ j)
    (hDa : a ≤ b+D) (hDb : b ≤ a+D) (q : ℕ)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (s d : G → OrderedSquareMeshVertex j M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (ext : G → Bool)
    (hExt : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d) (orderedAnnulusRectStrength (2*j) (2*j) M K g J)) ext)
    (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (hZ : ∀ X : ℕ, min a b ≤ X → X ≤ max a b → Z (orderedAnnulusFaceSite j q X y)) :
    orderedAnnulusLineRate K g D ≤
    orderedFKWeightedEvent
      (fun z => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusRectStrength (2*j) (2*j) M K g J) (z,ext))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusLocalMask w Z a') (orderedAnnulusSeamPoint j M q a y) (orderedAnnulusSeamPoint j M q b y)) := by
  let x := min a b
  let n := max a b-x
  have hx₀ : 0 < x := by dsimp [x]; omega
  have hx₁ : x+n < 2*j := by dsimp [x,n]; omega
  have hy' : y+0 ≤ 2*j := by omega
  have hx' : x+n ≤ 2*j := hx₁.le
  have hD : n ≤ D := by dsimp [x,n]; omega
  have h := orderedAnnulusAxisConnector_local (n:=n) (h:=0) (x:=x) (y:=y)
    hx₀ hy₀ hx₁ (by omega) hw hx' hy' q K g hK hg s d J hJ ext hExt Z (by
      intro X Y hX₀ hX₁ hY₀ hY₁
      have hEq : Y=y := by omega
      subst Y
      apply hZ X <;> dsimp [x,n] at * <;> omega)
  dsimp only at h
  rw [orderedAnnulusLineRate_horizontal,orderedAnnulusSeamPoint_translation,
    orderedAnnulusSeamPoint_translation] at h
  have h' := (orderedAnnulusLineRate_antitone hK hg.le hD).trans h
  have hmin : x+((0,0):OrderedRectSite n 0).1.val = min a b := by simp [x]
  have hmax : x+((Fin.last n,Fin.last 0):OrderedRectSite n 0).1.val = max a b := by
    simp [x,n]
  have h0 : y+((0,0):OrderedRectSite n 0).2.val = y := by simp
  have h1 : y+((Fin.last n,Fin.last 0):OrderedRectSite n 0).2.val = y := by simp
  rw [hmax,hmin,h0,h1] at h'
  by_cases hab : a ≤ b
  · simpa [min_eq_left hab,max_eq_right hab] using h'
  · have hba : b ≤ a := by omega
    rw [min_eq_right hba,max_eq_left hba] at h'
    have he (a' : OrderedSquareMeshEdge j M → Bool) :
        fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
          (orderedAnnulusLocalMask w Z a') (orderedAnnulusSeamPoint j M q b y)
          (orderedAnnulusSeamPoint j M q a y) =
        fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
          (orderedAnnulusLocalMask w Z a') (orderedAnnulusSeamPoint j M q a y)
          (orderedAnnulusSeamPoint j M q b y) :=
      propext ⟨fun h => Relation.EqvGen.symm _ _ h,fun h => Relation.EqvGen.symm _ _ h⟩
    simpa only [he] using h'

end TFIMCKG
