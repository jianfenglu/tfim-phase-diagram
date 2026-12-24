module
public import TFIMCKG.OrderedAnnulusSameSide

/-! Two adjacent inset sides can use a single common corner seam
point. If a contact lies past that inset point in the perimeter
parameter, the route backtracks only a bounded distance. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
set_option maxHeartbeats 800000

local instance (priority := high) orderedAdjacentSidesDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

theorem orderedIterateEmbedding_succ_right {X : Type*} (e : X ↪ X) (q : ℕ) (u : X) :
    orderedIterateEmbedding e (q+1) u = orderedIterateEmbedding e q (e u) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    show e (orderedIterateEmbedding e (q+1) u) = e (orderedIterateEmbedding e q (e u))
    rw [ih]

/-- The common physical seam point at the intersection of two
successive inset side lines, not just a shared abstract path vertex. -/
theorem orderedAnnulusSeamPoint_corner_same {j M q z : ℕ} (hz : z ≤ 2*j) :
    orderedAnnulusSeamPoint j M q (2*j-z) z = orderedAnnulusSeamPoint j M (q+1) z z := by
  unfold orderedAnnulusSeamPoint
  rw [orderedIterateEmbedding_succ_right]
  congr 1
  refine Prod.ext ?_ rfl
  refine Prod.ext ?_ ?_ <;> apply Fin.ext
  · have h₀ := (orderedAnnulusSeamAnchor_val (M:=M) (N:=2*j) (H:=2*j)
      (2*j-z) z 0 0 (by omega) hz).1
    have h₁ := (orderedAnnulusSeamAnchor_val (M:=M) (N:=2*j) (H:=2*j) z z 0 0 (by omega) hz).2
    change _ = ((orderedAnnulusSeamAnchor (2*j) (2*j) M z z 0 0).1.2.rev).val
    rw [Fin.val_rev,h₀,h₁]
    omega
  · have h₀ := (orderedAnnulusSeamAnchor_val (M:=M) (N:=2*j) (H:=2*j)
      (2*j-z) z 0 0 (by omega) hz).2
    have h₁ := (orderedAnnulusSeamAnchor_val (M:=M) (N:=2*j) (H:=2*j) z z 0 0 (by omega) hz).1
    change _ = (orderedAnnulusSeamAnchor (2*j) (2*j) M z z 0 0).1.1.val
    rw [h₀,h₁]
    omega

theorem orderedFKWeightedEvent_connected_symm {E V : Type*} [Fintype E]
    (W : (E → Bool) → ℝ) (s d : E → V) (mask : (E → Bool) → E → Bool) (x y : V) :
    orderedFKWeightedEvent W (fun a => fkIntrinsicConnected s d (mask a) x y) =
      orderedFKWeightedEvent W (fun a => fkIntrinsicConnected s d (mask a) y x) := by
  congr 1
  funext a
  exact propext ⟨fun h => Relation.EqvGen.symm _ _ h,fun h => Relation.EqvGen.symm _ _ h⟩

theorem orderedAnnulus_adjacent_distance {L a b z : ℕ} (ha : a ≤ L) (hz : z ≤ L) :
    (max a (L-z)-min a (L-z)) + (max b z-min b z) ≤ (L-a)+b+2*z := by omega

/-- Compose two ordered side bounds for arbitrary contact offsets.
The only additional exponential cost is at most exp(-2*zeta*z),
where z is the fixed prescribed inset depth. -/
theorem orderedAnnulusAdjacentSides_exponential {n h j M w a b pad step y₀ : ℕ}
    {G : Type*} [Fintype G]
    (ha₀ : 0 < a) (ha₁ : a < 2*j) (hb₀ : 0 < b) (hb₁ : b < 2*j)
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
    orderedAnnulusLineRate K g (pad+step)^4 *
      Real.exp (-ζ*(((2*j-a)+b+2*(y₀+y.val):ℕ):ℝ)) ≤
    orderedFKWeightedEvent
      (fun z => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusRectStrength (2*j) (2*j) M K g J) (z,ext))
      (fun a' => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusMeshMask w a')
        (orderedAnnulusSeamPoint j M q a (y₀+y.val))
        (orderedAnnulusSeamPoint j M (q+1) b (y₀+y.val))) := by
  let z := y₀+y.val
  let S := orderedAnnulusRectSrc s
  let D := orderedAnnulusRectDst d
  let Q := orderedAnnulusRectStrength (2*j) (2*j) M K g J
  let W := fun a' => fkBoundarySliceWeight S D Q (a',ext)
  let s' := S ∘ Sum.inl
  let d' := D ∘ Sum.inl
  let mask := @orderedAnnulusMeshMask j M w
  let A (u v) := orderedFKWeightedEvent W (fun a' => fkIntrinsicConnected s' d' (mask a') u v)
  let c := orderedAnnulusLineRate K g (pad+step)
  let P := fun t x => orderedAnnulusSeamPoint j M t x z
  have hc : 0 ≤ c := orderedAnnulusLineRate_nonneg hK _
  have hz₀ : 0 < z := by dsimp [z]; omega
  have hz₁ : z < 2*j := by dsimp [z]; have := y.isLt; omega
  have hK' (e : OrderedSquareMeshEdge j M ⊕ G) : 0 ≤ Q e := by
    rcases e with e|e
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) e
    · exact hJ e
  have hSide (u v t : ℕ) (hu : 0 < u) (hv : 0 < v) (hu' : u < 2*j) (hv' : v < 2*j) :
      c*Real.exp (-ζ*((max u v-min u v:ℕ):ℝ))*c ≤ A (P t u) (P t v) := by
    by_cases huv : u ≤ v
    · rw [max_eq_right huv,min_eq_left huv]
      exact orderedAnnulusSameSide_exponential hu huv hv' hpad hstep hy₀ hy hw
        x₁ x₂ y hStep hleft hright t K g hK hg s d J hJ ext hExt r ζ hζ hr hRef
    · have hvu : v ≤ u := by omega
      rw [max_eq_left hvu,min_eq_right hvu]
      unfold A
      rw [orderedFKWeightedEvent_connected_symm]
      exact orderedAnnulusSameSide_exponential hv hvu hu' hpad hstep hy₀ hy hw
        x₁ x₂ y hStep hleft hright t K g hK hg s d J hJ ext hExt r ζ hζ hr hRef
  have hA := hSide a (2*j-z) q ha₀ (by omega) ha₁ (by omega)
  have hB := hSide z b (q+1) hz₀ hb₀ hz₁ hb₁
  have hSame : P q (2*j-z) = P (q+1) z := orderedAnnulusSeamPoint_corner_same hz₁.le
  rw [← hSame] at hB
  have hReflexive : 1 ≤ A (P q (2*j-z)) (P q (2*j-z)) := by
    unfold A orderedFKWeightedEvent
    have he : (fun a' : OrderedSquareMeshEdge j M → Bool =>
        if fkIntrinsicConnected s' d' (mask a') (P q (2*j-z)) (P q (2*j-z)) then W a' else 0) = W := by
      funext a'; simp [show fkIntrinsicConnected s' d' (mask a') (P q (2*j-z)) (P q (2*j-z)) from
        Relation.EqvGen.refl _]
    have hNorm : 0 < ∑ a, W a := hExt
    rw [he,div_self hNorm.ne']
  have hJoin := @orderedFKExteriorSlice_maskedJoinThree_ge (OrderedSquareMeshEdge j M)
    (OrderedSquareMeshVertex j M) G inferInstance inferInstance inferInstance
    S D Q hK' ext hExt mask (orderedAnnulusMeshMask_mono w)
    (P q a) (P q (2*j-z)) (P q (2*j-z)) (P (q+1) b) _ 1 _
    (mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) hc) zero_le_one
    (mul_nonneg (mul_nonneg hc (Real.exp_pos _).le) hc) hA hReflexive hB
  have hLen := orderedAnnulus_adjacent_distance (a:=a) (b:=b) ha₁.le hz₁.le
  have hLen' :
      ((max a (2*j-z)-min a (2*j-z):ℕ):ℝ) + ((max z b-min z b:ℕ):ℝ) ≤
        (((2*j-a)+b+2*z:ℕ):ℝ) := by
    rw [← Nat.cast_add]
    rw [max_comm z b,min_comm z b]
    exact_mod_cast hLen
  let l₁ := ((max a (2*j-z)-min a (2*j-z):ℕ):ℝ)
  let l₂ := ((max z b-min z b:ℕ):ℝ)
  have hPay : Real.exp (-ζ*(((2*j-a)+b+2*z:ℕ):ℝ)) ≤ Real.exp (-ζ*l₁)*Real.exp (-ζ*l₂) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [l₁,l₂]
    nlinarith only [mul_le_mul_of_nonneg_left hLen' hζ]
  have hPay' := mul_le_mul_of_nonneg_left hPay (pow_nonneg hc 4)
  have he : c^4*(Real.exp (-ζ*l₁)*Real.exp (-ζ*l₂)) =
      c*Real.exp (-ζ*l₁)*c*1*(c*Real.exp (-ζ*l₂)*c) := by ring
  rw [he] at hPay'
  exact hPay'.trans hJoin

end TFIMCKG
