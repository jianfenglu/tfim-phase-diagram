module
public import TFIMCKG.OrderedAnnulusLocalMask

/-! Free reference box transfer with every local witness edge
retained by the specified common spatial support. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
set_option maxHeartbeats 650000

local instance (priority := high) orderedAnnulusPatchLocalDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

private theorem orderedSquareQuarterIter_strength_local (L M q : ℕ) (K g : ℝ) (f : OrderedAnnulusRectEdge L L M) :
    let J := graphFKCoupling (V:=OrderedRectSite L L) M (fun _ : OrderedRectBond L L => K) g
    J (orderedIterateEmbedding (orderedSquareQuarterMeshBonds L M).toEmbedding q f) = J f := by
  induction q with
  | zero => rfl
  | succ q ih =>
    let z := orderedIterateEmbedding (orderedSquareQuarterMeshBonds L M).toEmbedding q f
    have h : graphFKCoupling (V:=OrderedRectSite L L) M (fun _ : OrderedRectBond L L => K) g
        ((orderedSquareQuarterMeshBonds L M) z) =
        graphFKCoupling (V:=OrderedRectSite L L) M (fun _ : OrderedRectBond L L => K) g z := by
      rcases z with z|z <;> rfl
    exact h.trans ih

/-- The same free reference graph fits at each rotated position. -/
theorem orderedAnnulusRotatedPatch_local_rate {j w n h M x y : ℕ}
    {G : Type*} [Fintype G] (hx₀ : 0 < x) (hy₀ : 0 < y)
    (hx : x+n < 2*j) (hy : y+h < w) (hw : w ≤ j)
    (hx' : x+n ≤ 2*j) (hy' : y+h ≤ 2*j) (q : ℕ)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (s d : G → OrderedSquareMeshVertex j M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d) (orderedAnnulusRectStrength (2*j) (2*j) M K g J)) b)
    (u v : OrderedAnnulusRectVertex n h M)
    (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (hZ : ∀ u : OrderedRectSite n h,
      Z (orderedAnnulusFaceSite j q (x+u.1.val) (y+u.2.val))) :
    let R := orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q
    orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (@orderedRectBondSrc n h)) (graphFKDst (@orderedRectBondDst n h))
        (graphFKCoupling M (fun _ => K) g))
      (fun a => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) a u v) ≤
    orderedFKWeightedEvent
      (fun a => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusRectStrength (2*j) (2*j) M K g J) (a,b))
      (fun a => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusLocalMask w Z a)
        (R (orderedRectTranslateMeshSites M hx' hy' u)) (R (orderedRectTranslateMeshSites M hx' hy' v))) := by
  dsimp only
  let S := orderedAnnulusRectSrc s
  let D := orderedAnnulusRectDst d
  let K' := orderedAnnulusRectStrength (2*j) (2*j) M K g J
  let W := fun a => fkBoundarySliceWeight S D K' (a,b)
  let r := orderedIterateEmbedding (orderedSquareQuarterMeshBonds (2*j) M).toEmbedding q
  let R := orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q
  let e' := orderedRectTranslateMeshBonds M hx' hy'
  let z' := orderedRectTranslateMeshSites M hx' hy'
  let e := e'.trans r
  let z := z'.trans R
  let A (a : OrderedAnnulusRectEdge n h M → Bool) :=
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) a u v
  have hA : ∀ ⦃a a'⦄, a ≤ a' → A a → A a' := by
    intro a a' ha
    exact fkIntrinsicConnected_mono ha
  have hK' (f : OrderedSquareMeshEdge j M ⊕ G) : 0 ≤ K' f := by
    rcases f with f|f
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) f
    · exact hJ f
  let src := graphFKSrc (M:=M) (@orderedRectBondSrc n h)
  let dst := graphFKDst (M:=M) (@orderedRectBondDst n h)
  let Src := graphFKSrc (M:=M) (@orderedRectBondSrc (2*j) (2*j))
  let Dst := graphFKDst (M:=M) (@orderedRectBondDst (2*j) (2*j))
  have hInc (f) : (z (src f) = Src (e f) ∧ z (dst f) = Dst (e f)) ∨
      (z (src f) = Dst (e f) ∧ z (dst f) = Src (e f)) := by
    have h₁ := orderedRectTranslateMesh_incidence M hx' hy' f
    change (R (z' (src f)) = Src (r (e' f)) ∧ R (z' (dst f)) = Dst (r (e' f))) ∨
      (R (z' (src f)) = Dst (r (e' f)) ∧ R (z' (dst f)) = Src (r (e' f)))
    rw [h₁.1,h₁.2]
    exact orderedSquareQuarterIter_incidence (2*j) M q (e' f)
  have hCouple (f) : graphFKCoupling M (fun _ => K) g f = K' (.inl (e f)) := by
    have h := orderedSquareQuarterIter_strength_local (2*j) M q K g (e' f)
    change _ = graphFKCoupling M (fun _ => K) g (r (e' f))
    rw [h]
    rcases f with f|f <;> rfl
  have hRate := @orderedFKExteriorSlice_embedded_ge
    (OrderedAnnulusRectEdge n h M) (OrderedAnnulusRectVertex n h M)
    (OrderedSquareMeshEdge j M) (OrderedSquareMeshVertex j M) G
    inferInstance inferInstance inferInstance inferInstance inferInstance z e src dst S D
    (graphFKCoupling M (fun _ => K) g) K' hK' hInc hCouple b hb A hA
  apply hRate.trans
  apply orderedFKWeightedEvent_mono W (fun a => fkFreeBondMarginal_nonneg S D K' hK' _)
  intro a ha
  refine orderedIntrinsicConnected_map_forward_unordered z e src dst Src Dst (a ∘ e)
    (orderedAnnulusLocalMask w Z a) hInc ?_ ha
  intro f hf
  have hFit (u₀ : OrderedAnnulusRectVertex n h M) :
      orderedAnnulusInset j w ((z u₀).1.1.val,(z u₀).1.2.val) := by
    apply orderedSquareQuarterIter_inset q (z' u₀)
    obtain ⟨⟨u₁,u₂⟩,t⟩ := u₀
    change orderedAnnulusInset j w (x+u₁.val,y+u₂.val)
    have h₁ := u₁.isLt
    have h₂ := u₂.isLt
    unfold orderedAnnulusInset
    omega
  have hZF (u₀ : OrderedAnnulusRectVertex n h M) : Z (z u₀).1 := by
    rw [show z u₀ = R (z' u₀) from rfl,orderedAnnulusFaceSite_translation]
    exact hZ u₀.1
  have hs := hFit (src f)
  have hd := hFit (dst f)
  have hzs := hZF (src f)
  have hzd := hZF (dst f)
  rcases hInc f with hi|hi
  · rw [hi.1] at hs hzs
    rw [hi.2] at hd hzd
    rw [orderedAnnulusLocalMask_of_fit Z a (e f) hs hd hzs hzd]
    exact hf
  · rw [hi.1] at hs hzs
    rw [hi.2] at hd hzd
    rw [orderedAnnulusLocalMask_of_fit Z a (e f) hd hs hzd hzs]
    exact hf

end TFIMCKG
