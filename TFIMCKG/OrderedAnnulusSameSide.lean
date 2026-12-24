module
public import TFIMCKG.OrderedAnnulusShortHorizontal
public import TFIMCKG.OrderedAnnulusJoinThree

/-! Actual conditional joining on one side for *arbitrary* noncorner
offsets. Round the seam chain down, retain both bounded residual
connectors, and pay only the actual tangential length. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
set_option maxHeartbeats 700000

local instance (priority := high) orderedAnnulusSameSideDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

theorem orderedAnnulusSameSide_exponential {n h j M w a b pad step y₀ : ℕ}
    {G : Type*} [Fintype G]
    (ha₀ : 0 < a) (hab : a ≤ b) (hb₁ : b < 2*j)
    (hpad : pad+pad ≤ 2*j) (hstep : 0 < step)
    (hy₀ : 0 < y₀) (hy : y₀+h < w) (hw : w ≤ j)
    (x₁ x₂ : Fin (n+1)) (y : Fin (h+1))
    (hStep : x₂.val = x₁.val+step) (hleft : x₁.val < pad) (hright : n < x₁.val+pad)
    (q : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (s d : G → OrderedSquareMeshVertex j M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (ext : G → Bool)
    (hExt : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d) (orderedAnnulusRectStrength (2*j) (2*j) M K g J)) ext)
    (r ζ : ℝ) (hζ : 0 ≤ ζ) (hr : Real.exp (-ζ*(step:ℝ)) ≤ r)
    (hRef : r ≤ orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (M:=M) (@orderedRectBondSrc n h))
        (graphFKDst (M:=M) (@orderedRectBondDst n h)) (graphFKCoupling M (fun _ => K) g))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        a' ((x₁,y),0) ((x₂,y),0))) :
    orderedAnnulusLineRate K g (pad+step) * Real.exp (-ζ*((b-a:ℕ):ℝ)) *
      orderedAnnulusLineRate K g (pad+step) ≤
    orderedFKWeightedEvent
      (fun z => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusRectStrength (2*j) (2*j) M K g J) (z,ext))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusMeshMask w a')
        (orderedAnnulusSeamPoint j M q a (y₀+y.val))
        (orderedAnnulusSeamPoint j M q b (y₀+y.val))) := by
  let c := orderedAnnulusRoundedSide_cert hpad hleft hright hstep hab hb₁.le
  let z := y₀+y.val
  let P := fun t => orderedAnnulusSeamPoint j M q t z
  let S := orderedAnnulusRectSrc s
  let D := orderedAnnulusRectDst d
  let Q := orderedAnnulusRectStrength (2*j) (2*j) M K g J
  let W := fun a' => fkBoundarySliceWeight S D Q (a',ext)
  have hQ (e : OrderedSquareMeshEdge j M ⊕ G) : 0 ≤ Q e := by
    rcases e with e|e
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) e
    · exact hJ e
  have hz₀ : 0 < z := by dsimp [z]; omega
  have hz₁ : z < w := by dsimp [z]; have := y.isLt; omega
  have hA₀ : 0 < c.clampedA := by have := c.start_eq; have := c.start_positive; omega
  have hB₀ : 0 < c.stop := by have := c.stop_eq; omega
  have hB₁ : c.stop < 2*j := by
    have hFit := c.box_fits
    have hs := c.start_eq
    have hT := c.stop_eq
    have h1 := x₁.isLt
    omega
  have hA₁ : c.clampedA < 2*j := by have := c.stop_eq; omega
  have hRate₁ := orderedAnnulusShortHorizontal_rate (j:=j) (w:=w) (M:=M)
    (D:=pad+step) ha₀ hA₀ (hab.trans_lt hb₁) hA₁
    hz₀ hz₁ hw (by have := c.start_move_left; omega) (by have := c.start_move_right; omega)
    q K g hK hg s d J hJ ext hExt
  have hRate₂ := orderedAnnulusShortHorizontal_rate (j:=j) (w:=w) (M:=M)
    (D:=pad+step) hB₀ (ha₀.trans_le hab) hB₁ hb₁ hz₀ hz₁ hw
    (by have := c.end_move_right; omega) (by simpa only [Nat.add_assoc] using c.end_move_left)
    q K g hK hg s d J hJ ext hExt
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le.trans hr
  have hMidRaw := orderedAnnulusRotatedStraight_supported q c.start y₀ step c.blocks
    c.start_positive hy₀ c.box_fits hy hw x₁ x₂ y hStep K g hK hg s d J hJ ext hExt r hr₀ hRef
  dsimp only at hMidRaw
  rw [← orderedAnnulusSeamPoint_eq_anchor,← orderedAnnulusSeamPoint_eq_anchor,
    c.start_eq,zero_mul,add_zero,← c.stop_eq] at hMidRaw
  have hMid := (orderedAnnulus_blockExponent hζ hr c.paid_length).trans hMidRaw
  have hLine := orderedAnnulusLineRate_nonneg (g:=g) hK (pad+step)
  have hFinal := @orderedFKExteriorSlice_maskedJoinThree_ge (OrderedSquareMeshEdge j M)
    (OrderedSquareMeshVertex j M) G inferInstance inferInstance inferInstance
    S D Q hQ ext hExt _ (orderedAnnulusMeshMask_mono w)
    (P a) (P c.clampedA) (P c.stop) (P b) _ _ _
    hLine (Real.exp_pos _).le hLine hRate₁ hMid hRate₂
  simpa [S,D,Q,P,z,orderedAnnulusRectSrc,orderedAnnulusRectDst,Function.comp_def] using hFinal

end TFIMCKG
