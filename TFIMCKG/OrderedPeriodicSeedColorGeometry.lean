module
public import TFIMCKG.OrderedPeriodicLocalArmRegistration
public import TFIMCKG.OrderedBlockResidueColors

/-! Actual small-seed torus boxes are disjoint on each residue
class whenever the measured cores and their seed collars are
inset from the physical seam. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedPeriodicCoordinate_ball_iff_of_inset {L : ℕ} (R : ℕ) (x y : Fin L)
    (hxL : R≤x.val) (hxR : x.val+R<L) :
    disorderedCoordinateDistance .periodic x y≤R ↔Nat.dist x.val y.val≤R := by
  have hy := y.isLt
  unfold disorderedCoordinateDistance Nat.dist
  simp only [min_def]
  split_ifs <;> omega

theorem orderedPeriodicSeed_disjoint_on_color {L M : ℕ} [NeZero L]
    (R d : ℕ) (hd : 2*R<d) (hTor : 2*R+3≤L) {x y : Site L} (hne : x≠y)
    (hxL : R≤x.1.val ∧ R≤x.2.val) (hxR : x.1.val+R<L ∧ x.2.val+R<L)
    (hyL : R≤y.1.val ∧ R≤y.2.val) (hyR : y.1.val+R<L ∧ y.2.val+R<L)
    (hColor : orderedBlockResidueColor d (by omega) (x.1.val,x.2.val)=
      orderedBlockResidueColor d (by omega) (y.1.val,y.2.val)) :
    Disjoint (Set.range (orderedTorusCompareEdge hTor M (orderedTorusCenterOffset hTor x)))
      (Set.range (orderedTorusCompareEdge hTor M (orderedTorusCenterOffset hTor y))) := by
  apply Set.disjoint_left.mpr
  intro e he₁ he₂
  let z := fkTrotterSrc e
  have hZX := (orderedTorusCompareEdge_range hTor M (orderedTorusCenterOffset hTor x) e).mp he₁
  have hZY := (orderedTorusCompareEdge_range hTor M (orderedTorusCenterOffset hTor y) e).mp he₂
  have hX := (orderedCenteredSup_chart_range hTor M (x,(0 : Fin (M+1))) z).mp hZX.1
  have hY := (orderedCenteredSup_chart_range hTor M (y,(0 : Fin (M+1))) z).mp hZY.1
  have hNe : (x.1.val,x.2.val)≠(y.1.val,y.2.val) := fun h=>hne
    (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
  have hD := ordered_sameColor_boxes_disjoint R d hd hNe hColor
  have hSep := Set.disjoint_left.mp hD
  apply hSep (a:=(z.1.1.val,z.1.2.val))
  · have h₁ := (orderedPeriodicCoordinate_ball_iff_of_inset R x.1 z.1.1 hxL.1 hxR.1).mp
      ((le_max_left _ _).trans hX)
    have h₂ := (orderedPeriodicCoordinate_ball_iff_of_inset R x.2 z.1.2 hxL.2 hxR.2).mp
      ((le_max_right _ _).trans hX)
    change x.1.val≤z.1.1.val+R ∧ z.1.1.val≤x.1.val+R ∧
      x.2.val≤z.1.2.val+R ∧ z.1.2.val≤x.2.val+R
    unfold Nat.dist at h₁ h₂
    omega
  · have h₁ := (orderedPeriodicCoordinate_ball_iff_of_inset R y.1 z.1.1 hyL.1 hyR.1).mp
      ((le_max_left _ _).trans hY)
    have h₂ := (orderedPeriodicCoordinate_ball_iff_of_inset R y.2 z.1.2 hyL.2 hyR.2).mp
      ((le_max_right _ _).trans hY)
    change y.1.val≤z.1.1.val+R ∧ z.1.1.val≤y.1.val+R ∧
      y.2.val≤z.1.2.val+R ∧ z.1.2.val≤y.2.val+R
    unfold Nat.dist at h₁ h₂
    omega

end TFIMCKG
