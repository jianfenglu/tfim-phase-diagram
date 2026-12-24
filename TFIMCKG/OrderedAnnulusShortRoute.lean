module
public import TFIMCKG.OrderedAnnulusAdjacentSides

/-! The normalized short-perimeter route between actual interior seam
vertices. The common rate covers both zero and one corner turns and
all noncorner offsets, with a single fixed prefactor. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

local instance (priority := high) orderedShortRouteDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

theorem orderedAnnulusLineRate_le_one {K g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g) (D : ℕ) :
    orderedAnnulusLineRate K g D ≤ 1 := by
  unfold orderedAnnulusLineRate
  have hR : 0 ≤ 1-Real.exp (-K) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK))
  have hU : 1-Real.exp (-K) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  calc
    _ ≤ 1*1 := mul_le_mul
      (Real.exp_le_one_iff.mpr (by
        have hD : 0 ≤ (D:ℝ)+1 := by positivity
        nlinarith only [mul_nonneg hg hD]))
      (pow_le_one₀ hR hU) (pow_nonneg hR _) zero_le_one
    _ = 1 := one_mul _

theorem orderedAnnulusShortRoute_exponential {n h j M w p l pad step y₀ : ℕ}
    {G : Type*} [Fintype G]
    (hj : 0 < j) (hl : l < 2*j)
    (hp₀ : 0 < orderedAnnulusFaceOffset j p) (hp₁ : 0 < orderedAnnulusFaceOffset j (p+l))
    (hpad : pad+pad ≤ 2*j) (hstep : 0 < step)
    (hy₀ : 0 < y₀) (hy : y₀+h < w) (hw : w ≤ j)
    (x₁ x₂ : Fin (n+1)) (y : Fin (h+1))
    (hStep : x₂.val = x₁.val+step) (hleft : x₁.val < pad) (hright : n < x₁.val+pad)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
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
    (orderedAnnulusLineRate K g (pad+step)^4 * Real.exp (-ζ*((2*(y₀+y.val):ℕ):ℝ))) *
      Real.exp (-ζ*(l:ℝ)) ≤
    orderedFKWeightedEvent
      (fun z => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusRectStrength (2*j) (2*j) M K g J) (z,ext))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusMeshMask w a')
        (orderedAnnulusSeamPoint j M (orderedAnnulusFaceIndex j p)
          (orderedAnnulusFaceOffset j p) (y₀+y.val))
        (orderedAnnulusSeamPoint j M (orderedAnnulusFaceIndex j (p+l))
          (orderedAnnulusFaceOffset j (p+l)) (y₀+y.val))) := by
  let a := orderedAnnulusFaceOffset j p
  let b := orderedAnnulusFaceOffset j (p+l)
  let q := orderedAnnulusFaceIndex j p
  let z := y₀+y.val
  let c := orderedAnnulusLineRate K g (pad+step)
  have ha : a < 2*j := Nat.mod_lt _ (by omega)
  have hb : b < 2*j := Nat.mod_lt _ (by omega)
  have hc : 0 ≤ c := orderedAnnulusLineRate_nonneg hK _
  have hc' : c ≤ 1 := orderedAnnulusLineRate_le_one hK hg.le _
  rcases orderedAnnulus_shortPerimeter_segments hj hl with ⟨hq,hd⟩|⟨hq,hd⟩
  · rw [hq]
    have hd' : b-a = l := by change b = a+l at hd; omega
    have hab : a ≤ b := by change b = a+l at hd; omega
    have h := orderedAnnulusSameSide_exponential hp₀ hab hb hpad hstep hy₀ hy hw
      x₁ x₂ y hStep hleft hright q K g hK hg s d J hJ ext hExt r ζ hζ hr hRef
    rw [hd'] at h
    apply le_trans _ h
    have h₂ : c^4 ≤ c^2 := pow_le_pow_of_le_one hc hc' (by norm_num)
    have h₁ : Real.exp (-ζ*((2*z:ℕ):ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hZ : 0 ≤ ((2*z:ℕ):ℝ) := by positivity
        nlinarith only [mul_nonneg hζ hZ])
    have hd₀ : c^4 * Real.exp (-ζ*((2*z:ℕ):ℝ)) ≤ c^2 := by
      simpa using mul_le_mul h₂ h₁ (Real.exp_pos _).le (pow_nonneg hc 2)
    change _ ≤ c*Real.exp (-ζ*(l:ℝ))*c
    calc
      _ ≤ c^2*Real.exp (-ζ*(l:ℝ)) := mul_le_mul_of_nonneg_right hd₀ (Real.exp_pos _).le
      _ = _ := by ring
  · rw [hq]
    have hh := orderedAnnulusAdjacentSides_exponential hp₀ ha hp₁ hb hpad hstep hy₀ hy hw
      x₁ x₂ y hStep hleft hright q K g hK hg s d J hJ ext hExt r ζ hζ hr hRef
    change (2*j-a)+b = l at hd
    rw [hd] at hh
    apply le_trans _ hh
    rw [Nat.cast_add]
    have he : Real.exp (-ζ*((2*z:ℕ):ℝ))*Real.exp (-ζ*(l:ℝ)) =
        Real.exp (-ζ*((l:ℝ)+((2*z:ℕ):ℝ))) := by rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc,he]

end TFIMCKG
