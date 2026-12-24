module
public import TFIMCKG.OrderedAnnulusCutoffAdjacent
public import TFIMCKG.OrderedAnnulusLocalRoute

/-! Exact local support of all patches used in a short perimeter route. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

local instance (priority := high) orderedShortRouteLocalDecEqCutoff (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

theorem orderedAnnulusShortRoute_cutoff {n h j M w p l pad step y₀ : ℕ}
    {G : Type*} [Fintype G]
    (hj : 0 < j) (hl : l < 2*j)
    (hp₀ : 0 < orderedAnnulusFaceOffset j p) (hp₁ : 0 < orderedAnnulusFaceOffset j (p+l))
    (hpad : pad+pad ≤ 2*j) (hstep : 0 < step)
    (hy₀ : 0 < y₀) (hy : y₀+h < w) (hw : w ≤ j)
    (x₁ x₂ : Fin (n+1)) (y : Fin (h+1))
    (hStep : x₂.val = x₁.val+step) (hleft : x₁.val < pad) (hright : n < x₁.val+pad)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (c : OrderedAnnulusCutoff j M w K g)
    (s d : G → OrderedSquareMeshVertex j M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (ext : G → Bool)
    (hExt : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d) (orderedAnnulusCutoffSum c J)) ext)
    (hZ : orderedAnnulusLocalRouteSupport j w c.carrier p l (pad+step+n) (y₀+y.val))
    (r ζ : ℝ) (hζ : 0 ≤ ζ) (hr : Real.exp (-ζ*(step:ℝ)) ≤ r)
    (hRef : r ≤ orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (M:=M) (@orderedRectBondSrc n h))
        (graphFKDst (M:=M) (@orderedRectBondDst n h)) (graphFKCoupling M (fun _ => K) g))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        a' ((x₁,y),0) ((x₂,y),0))) :
    (orderedAnnulusLineRate K g (pad+step)^4 * Real.exp (-ζ*((2*(y₀+y.val):ℕ):ℝ))) *
      Real.exp (-ζ*(l:ℝ)) ≤
    orderedFKWeightedEvent
      (fun z => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusCutoffSum c J) (z,ext))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusLocalMask w c.carrier a')
        (orderedAnnulusSeamPoint j M (orderedAnnulusFaceIndex j p)
          (orderedAnnulusFaceOffset j p) (y₀+y.val))
        (orderedAnnulusSeamPoint j M (orderedAnnulusFaceIndex j (p+l))
          (orderedAnnulusFaceOffset j (p+l)) (y₀+y.val))) := by
  let a := orderedAnnulusFaceOffset j p
  let b := orderedAnnulusFaceOffset j (p+l)
  let q := orderedAnnulusFaceIndex j p
  let z := y₀+y.val
  let rc := orderedAnnulusLineRate K g (pad+step)
  have ha : a < 2*j := Nat.mod_lt _ (by omega)
  have hb : b < 2*j := Nat.mod_lt _ (by omega)
  have hc : 0 ≤ rc := orderedAnnulusLineRate_nonneg hK _
  have hc' : rc ≤ 1 := orderedAnnulusLineRate_le_one hK hg.le _
  rcases orderedAnnulus_shortPerimeter_segments hj hl with ⟨hq,hd⟩|⟨hq,hd⟩
  · rw [hq]
    have hd' : b-a = l := by change b = a+l at hd; omega
    have hab : a ≤ b := by change b = a+l at hd; omega
    have h := orderedAnnulusSameSide_cutoff hp₀ hab hb hpad hstep hy₀ hy hw
      x₁ x₂ y hStep hleft hright q K g hK hg c s d J hJ ext hExt (hZ.1 hq) r ζ hζ hr hRef
    rw [hd'] at h
    apply le_trans _ h
    have h₂ : rc^4 ≤ rc^2 := pow_le_pow_of_le_one hc hc' (by norm_num)
    have h₁ : Real.exp (-ζ*((2*z:ℕ):ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hZ : 0 ≤ ((2*z:ℕ):ℝ) := by positivity
        nlinarith only [mul_nonneg hζ hZ])
    have hd₀ : rc^4 * Real.exp (-ζ*((2*z:ℕ):ℝ)) ≤ rc^2 := by
      simpa using mul_le_mul h₂ h₁ (Real.exp_pos _).le (pow_nonneg hc 2)
    change _ ≤ rc*Real.exp (-ζ*(l:ℝ))*rc
    calc
      _ ≤ rc^2*Real.exp (-ζ*(l:ℝ)) := mul_le_mul_of_nonneg_right hd₀ (Real.exp_pos _).le
      _ = _ := by ring
  · rw [hq]
    have hh := orderedAnnulusAdjacentSides_cutoff hp₀ ha hp₁ hb hpad hstep hy₀ hy hw
      x₁ x₂ y hStep hleft hright q K g hK hg c s d J hJ ext hExt ((hZ.2 hq).1) (by simpa only [hq] using (hZ.2 hq).2) r ζ hζ hr hRef
    change (2*j-a)+b = l at hd
    rw [hd] at hh
    apply le_trans _ hh
    rw [Nat.cast_add]
    have he : Real.exp (-ζ*((2*z:ℕ):ℝ))*Real.exp (-ζ*(l:ℝ)) =
        Real.exp (-ζ*((l:ℝ)+((2*z:ℕ):ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc,he]

end TFIMCKG
