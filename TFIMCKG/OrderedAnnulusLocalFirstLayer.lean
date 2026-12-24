module
public import TFIMCKG.OrderedAnnulusLocalVertical
public import TFIMCKG.OrderedAnnulusLocalFootprint

/-! Bring both endpoints of the full short route to the physical
first inward layer. Two finite-energy vertical links cost only
fixed constants independent of perimeter length and mesh. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

local instance (priority := high) orderedAnnulusFirstLayerLocalDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

theorem orderedAnnulusFirstLayer_local {n h j M w p l pad step y₀ : ℕ}
    {G : Type*} [Fintype G]
    (hj : 0 < j) (hl : l < 2*j)
    (hp₀ : 0 < orderedAnnulusFaceOffset j p) (hp₁ : 0 < orderedAnnulusFaceOffset j (p+l))
    (hpad : pad+pad ≤ 2*j) (hstep : 0 < step)
    (hy₀ : 0 < y₀) (hy : y₀+h < w) (hw₀ : 1 < w) (hw : w ≤ j)
    (x₁ x₂ : Fin (n+1)) (y : Fin (h+1))
    (hStep : x₂.val = x₁.val+step) (hleft : x₁.val < pad) (hright : n < x₁.val+pad)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (s d : G → OrderedSquareMeshVertex j M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (ext : G → Bool)
    (hExt : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d) (orderedAnnulusRectStrength (2*j) (2*j) M K g J)) ext)
    (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (hZ : orderedAnnulusLocalRouteSupport j w Z p l (pad+step+n) (y₀+y.val))
    (hZ₀ : ∀ t < w, Z (orderedAnnulusFaceSite j (orderedAnnulusFaceIndex j p) (orderedAnnulusFaceOffset j p) t))
    (hZ₁ : ∀ t < w, Z (orderedAnnulusFaceSite j (orderedAnnulusFaceIndex j (p+l)) (orderedAnnulusFaceOffset j (p+l)) t))
    (r ζ : ℝ) (hζ : 0 ≤ ζ) (hr : Real.exp (-ζ*(step:ℝ)) ≤ r)
    (hRef : r ≤ orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (M:=M) (@orderedRectBondSrc n h))
        (graphFKDst (M:=M) (@orderedRectBondDst n h)) (graphFKCoupling M (fun _ => K) g))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        a' ((x₁,y),0) ((x₂,y),0))) :
    orderedAnnulusLineRate K g w *
      ((orderedAnnulusLineRate K g (pad+step)^4 * Real.exp (-ζ*((2*(y₀+y.val):ℕ):ℝ))) *
      Real.exp (-ζ*(l:ℝ))) * orderedAnnulusLineRate K g w ≤
    orderedFKWeightedEvent
      (fun z => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusRectStrength (2*j) (2*j) M K g J) (z,ext))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusLocalMask w Z a')
        (orderedAnnulusSeamPoint j M (orderedAnnulusFaceIndex j p)
          (orderedAnnulusFaceOffset j p) 1)
        (orderedAnnulusSeamPoint j M (orderedAnnulusFaceIndex j (p+l))
          (orderedAnnulusFaceOffset j (p+l)) 1)) := by
  let a := orderedAnnulusFaceOffset j p
  let b := orderedAnnulusFaceOffset j (p+l)
  let q₀ := orderedAnnulusFaceIndex j p
  let q₁ := orderedAnnulusFaceIndex j (p+l)
  let z := y₀+y.val
  have ha : a < 2*j := Nat.mod_lt _ (by omega)
  have hb : b < 2*j := Nat.mod_lt _ (by omega)
  have hz₀ : 0 < z := by dsimp [z]; omega
  have hz₁ : z < w := by dsimp [z]; have := y.isLt; omega
  have hIn := orderedAnnulusShortVertical_local (j:=j) (w:=w) (M:=M)
    (a:=1) (b:=z) (D:=w) (by omega) hz₀ hw₀ hz₁ hp₀ ha hw
    (by omega) (by omega) q₀ K g hK hg s d J hJ ext hExt Z (by intro X hX hX'; exact hZ₀ X (by omega))
  have hOut := orderedAnnulusShortVertical_local (j:=j) (w:=w) (M:=M)
    (a:=z) (b:=1) (D:=w) hz₀ (by omega) hz₁ hw₀ hp₁ hb hw
    (by omega) (by omega) q₁ K g hK hg s d J hJ ext hExt Z (by intro X hX hX'; exact hZ₁ X (by omega))
  have hMiddle := orderedAnnulusShortRoute_local hj hl hp₀ hp₁ hpad hstep
    hy₀ hy hw x₁ x₂ y hStep hleft hright K g hK hg s d J hJ ext hExt Z hZ r ζ hζ hr hRef
  let S := orderedAnnulusRectSrc s
  let D := orderedAnnulusRectDst d
  let Q := orderedAnnulusRectStrength (2*j) (2*j) M K g J
  have hQ (e : OrderedSquareMeshEdge j M ⊕ G) : 0 ≤ Q e := by
    rcases e with e|e
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) e
    · exact hJ e
  have hLine := orderedAnnulusLineRate_nonneg (g:=g) hK w
  have hCore : 0 ≤ (orderedAnnulusLineRate K g (pad+step)^4 * Real.exp (-ζ*((2*z:ℕ):ℝ))) *
      Real.exp (-ζ*(l:ℝ)) := by
    exact mul_nonneg (mul_nonneg (pow_nonneg (orderedAnnulusLineRate_nonneg hK _) 4)
      (Real.exp_pos _).le) (Real.exp_pos _).le
  have hFinal := @orderedFKExteriorSlice_maskedJoinThree_ge (OrderedSquareMeshEdge j M)
    (OrderedSquareMeshVertex j M) G inferInstance inferInstance inferInstance
    S D Q hQ ext hExt _ (orderedAnnulusLocalMask_mono w Z)
    (orderedAnnulusSeamPoint j M q₀ a 1) (orderedAnnulusSeamPoint j M q₀ a z)
    (orderedAnnulusSeamPoint j M q₁ b z) (orderedAnnulusSeamPoint j M q₁ b 1)
    _ _ _ hLine hCore hLine hIn hMiddle hOut
  simpa [S,D,Q,q₀,q₁,a,b,z,orderedAnnulusRectSrc,orderedAnnulusRectDst,Function.comp_def] using hFinal

/-- The two old contacts and both clearance rods lie in the same local patch. -/
theorem orderedAnnulusLocalRouteSupport_endpoint {j w p l d z : ℕ}
    (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (hj : 0 < j) (hl : l < 2*j)
    (hZ : orderedAnnulusLocalRouteSupport j w Z p l d z) :
    (∀ Y < w, Z (orderedAnnulusFaceSite j (orderedAnnulusFaceIndex j p) (orderedAnnulusFaceOffset j p) Y)) ∧
    (∀ Y < w, Z (orderedAnnulusFaceSite j (orderedAnnulusFaceIndex j (p+l)) (orderedAnnulusFaceOffset j (p+l)) Y)) := by
  have ha : orderedAnnulusFaceOffset j p < 2*j := Nat.mod_lt _ (by omega)
  have hb : orderedAnnulusFaceOffset j (p+l) < 2*j := Nat.mod_lt _ (by omega)
  rcases orderedAnnulus_shortPerimeter_segments hj hl with ⟨hq,_⟩|⟨hq,_⟩
  · constructor
    · intro Y hY
      apply hZ.1 hq _ Y <;> omega
    · intro Y hY
      rw [hq]
      apply hZ.1 hq _ Y <;> omega
  · constructor
    · intro Y hY
      apply (hZ.2 hq).1 _ Y <;> omega
    · intro Y hY
      apply (hZ.2 hq).2 _ Y <;> omega

end TFIMCKG
