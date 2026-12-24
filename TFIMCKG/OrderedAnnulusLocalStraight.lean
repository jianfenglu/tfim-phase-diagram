module
public import TFIMCKG.OrderedAnnulusLocalPatch

/-! Assemble a true straight chain on any of the four sides with all successful witness
edges supported within the strict inset annulus. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
set_option maxHeartbeats 500000

local instance (priority := high) orderedAnnulusFourSidesLocalDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

theorem orderedAnnulusRotatedStraight_local {n h j M width : ℕ}
    {G : Type*} [Fintype G]
    (q x₀ y₀ step blocks : ℕ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hx : x₀+blocks*step+n < 2*j) (hy : y₀+h < width) (hwidth : width ≤ j)
    (x₁ x₂ : Fin (n+1)) (y : Fin (h+1)) (hStep : x₂.val = x₁.val+step)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (extS extD : G → OrderedSquareMeshVertex j M)
    (extJ : G → ℝ) (hJ : ∀ e, 0 ≤ extJ e)
    (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc extS) (orderedAnnulusRectDst extD)
      (orderedAnnulusRectStrength (2*j) (2*j) M K g extJ)) b)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (hZ : ∀ X Y : ℕ, x₀ ≤ X → X ≤ x₀+blocks*step+n → y₀ ≤ Y → Y ≤ y₀+h →
      Z (orderedAnnulusFaceSite j q X Y))
    (hRef : ρ ≤ orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (M:=M) (@orderedRectBondSrc n h))
        (graphFKDst (M:=M) (@orderedRectBondDst n h)) (graphFKCoupling M (fun _ => K) g))
      (fun w => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        w ((x₁,y),0) ((x₂,y),0))) :
    let R := orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q
    ρ^blocks ≤ orderedFKWeightedEvent
      (fun w => fkBoundarySliceWeight (orderedAnnulusRectSrc extS) (orderedAnnulusRectDst extD)
        (orderedAnnulusRectStrength (2*j) (2*j) M K g extJ) (w,b))
      (fun w => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) (orderedAnnulusLocalMask width Z w)
        (R (orderedAnnulusSeamAnchor (2*j) (2*j) M (x₀+x₁.val) (y₀+y.val) step 0))
        (R (orderedAnnulusSeamAnchor (2*j) (2*j) M (x₀+x₁.val) (y₀+y.val) step blocks))) := by
  dsimp only
  let R := orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q
  let F := OrderedSquareMeshEdge j M
  let α := OrderedSquareMeshVertex j M
  let e := OrderedAnnulusRectEdge n h M
  let β := OrderedAnnulusRectVertex n h M
  let src := graphFKSrc (M:=M) (@orderedRectBondSrc n h)
  let dst := graphFKDst (M:=M) (@orderedRectBondDst n h)
  let S := orderedAnnulusRectSrc extS
  let D := orderedAnnulusRectDst extD
  let J := orderedAnnulusRectStrength (2*j) (2*j) M K g extJ
  let W := fun w => fkBoundarySliceWeight S D J (w,b)
  let Ref (z : e → Bool) := fkIntrinsicConnected src dst z ((x₁,y),0) ((x₂,y),0)
  let path := orderedAnnulusSeamAnchor (2*j) (2*j) M (x₀+x₁.val) (y₀+y.val) step
  have hAll (f : F ⊕ G) : 0 ≤ J f := by
    rcases f with f|f
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) f
    · exact hJ f
  have hFit (i) (hi : i < blocks) : x₀+i*step+n < 2*j := by
    have hm := Nat.mul_le_mul_right step hi.le
    omega
  have hy' : y₀+h ≤ 2*j := by omega
  let ev (i) (hi : i < blocks) : β ↪ α := orderedRectTranslateMeshSites M (hFit i hi).le hy'
  have hAnchor₁ (i : ℕ) (hi : i < blocks) : ev i hi ((x₁,y),0) = path i := by
    refine Prod.ext ?_ (by rfl)
    refine Prod.ext ?_ ?_ <;> apply Fin.ext
    · have hi' : x₀+x₁.val+i*step ≤ 2*j := by
        have hN := hFit i hi
        have h1 := x₁.isLt
        omega
      have hv := (orderedAnnulusSeamAnchor_val (M:=M) _ _ _ _ hi' (by have := y.isLt; omega)).1
      change x₀+i*step+x₁.val = (path i).1.1.val
      rw [show (path i).1.1.val = x₀+x₁.val+i*step from hv]
      omega
    · have hy' : y₀+y.val ≤ 2*j := by have := y.isLt; omega
      change y₀+y.val = (path i).1.2.val
      exact ((orderedAnnulusSeamAnchor_val (M:=M) _ _ _ _ (by
        have hN := hFit i hi
        have := x₁.isLt
        omega) hy').2).symm
  have hAnchor₂ (i : ℕ) (hi : i < blocks) : ev i hi ((x₂,y),0) = path (i+1) := by
    refine Prod.ext ?_ (by rfl)
    refine Prod.ext ?_ ?_ <;> apply Fin.ext
    · have hi' : x₀+x₁.val+(i+1)*step ≤ 2*j := by
        have hN := hFit i hi
        have h2 := x₂.isLt
        rw [Nat.add_mul,one_mul]
        omega
      have hv := (orderedAnnulusSeamAnchor_val (M:=M) _ _ _ _ hi' (by have := y.isLt; omega)).1
      change x₀+i*step+x₂.val = (path (i+1)).1.1.val
      rw [show (path (i+1)).1.1.val = x₀+x₁.val+(i+1)*step from hv,Nat.add_mul,one_mul]
      omega
    · have hy' : y₀+y.val ≤ 2*j := by have := y.isLt; omega
      change y₀+y.val = (path (i+1)).1.2.val
      refine ((orderedAnnulusSeamAnchor_val (M:=M) _ _ _ _ ?_ hy').2).symm
      have hN := hFit i hi
      have h2 := x₂.isLt
      rw [Nat.add_mul,one_mul]
      omega
  have hRate (i) (hi : i < blocks) :
      ρ ≤ orderedFKWeightedEvent W (fun a =>
        fkIntrinsicConnected (S ∘ Sum.inl) (D ∘ Sum.inl) (orderedAnnulusLocalMask width Z a)
          (R (path i)) (R (path (i+1)))) := by
    have hx' : x₀+i*step+n ≤ 2*j := (hFit i hi).le
    have hx₀' : 0 < x₀+i*step := by omega
    have he := orderedAnnulusRotatedPatch_local_rate hx₀' hy₀ (hFit i hi) hy hwidth
      hx' hy' q K g hK hg extS extD extJ hJ b hb ((x₁,y),0) ((x₂,y),0) Z (by
        intro u
        apply hZ
        · omega
        · have hmul := Nat.mul_le_mul_right step hi.le
          have hu := u.1.isLt
          omega
        · omega
        · have hu := u.2.isLt
          omega)
    have he' : ρ ≤ orderedFKWeightedEvent W (fun a =>
        fkIntrinsicConnected (S ∘ Sum.inl) (D ∘ Sum.inl) (orderedAnnulusLocalMask width Z a)
          (R (ev i hi ((x₁,y),0))) (R (ev i hi ((x₂,y),0)))) := hRef.trans he
    rwa [hAnchor₁ i hi,hAnchor₂ i hi] at he'
  have h := @orderedFKExteriorSlice_maskedChain_ge F α G inferInstance inferInstance inferInstance
    S D J hAll b hb _ (orderedAnnulusLocalMask_mono width Z) blocks (fun i => R (path i)) (fun _ => ρ) (fun _ _ => hρ) hRate
  simpa [Finset.prod_const,Finset.card_range,S,D,J,path,R,orderedAnnulusRectSrc,
    orderedAnnulusRectDst,Function.comp_def] using h

end TFIMCKG
