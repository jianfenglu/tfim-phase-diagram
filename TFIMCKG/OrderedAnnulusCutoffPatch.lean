module
public import TFIMCKG.OrderedAnnulusCutoffStrength

/-! Free reference box transfer with every local witness edge
retained by the specified common spatial support. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
set_option maxHeartbeats 650000

local instance (priority := high) orderedAnnulusPatchLocalDecEqCutoff (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

private theorem orderedSquareQuarterIter_strength_cutoff (L M q : ℕ) (K g : ℝ) (f : OrderedAnnulusRectEdge L L M) :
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
theorem orderedAnnulusRotatedPatch_cutoff_rate {j w n h M x y : ℕ}
    {G : Type*} [Fintype G] (hx₀ : 0 < x) (hy₀ : 0 < y)
    (hx : x+n < 2*j) (hy : y+h < w) (hw : w ≤ j)
    (hx' : x+n ≤ 2*j) (hy' : y+h ≤ 2*j) (q : ℕ)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (c : OrderedAnnulusCutoff j M w K g)
    (s d : G → OrderedSquareMeshVertex j M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d) (orderedAnnulusCutoffSum c J)) b)
    (u v : OrderedAnnulusRectVertex n h M)
    (hZ : ∀ u : OrderedRectSite n h,
      c.carrier (orderedAnnulusFaceSite j q (x+u.1.val) (y+u.2.val))) :
    let R := orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q
    orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (@orderedRectBondSrc n h)) (graphFKDst (@orderedRectBondDst n h))
        (graphFKCoupling M (fun _ => K) g))
      (fun a => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) a u v) ≤
    orderedFKWeightedEvent
      (fun a => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusCutoffSum c J) (a,b))
      (fun a => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusLocalMask w c.carrier a)
        (R (orderedRectTranslateMeshSites M hx' hy' u)) (R (orderedRectTranslateMeshSites M hx' hy' v))) := by
  dsimp only
  let S := orderedAnnulusRectSrc s
  let D := orderedAnnulusRectDst d
  let K' := orderedAnnulusCutoffSum c J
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
    · exact c.nonneg f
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
  have hZF (u₀ : OrderedAnnulusRectVertex n h M) : c.carrier (z u₀).1 := by
    rw [show z u₀ = R (z' u₀) from rfl,orderedAnnulusFaceSite_translation]
    exact hZ u₀.1
  have hFit (u₀ : OrderedAnnulusRectVertex n h M) :
      orderedAnnulusInset j w ((z u₀).1.1.val,(z u₀).1.2.val) := by
    apply orderedSquareQuarterIter_inset q (z' u₀)
    obtain ⟨⟨u₁,u₂⟩,t⟩ := u₀
    change orderedAnnulusInset j w (x+u₁.val,y+u₂.val)
    have h₁ := u₁.isLt
    have h₂ := u₂.isLt
    unfold orderedAnnulusInset
    omega
  have hCouple (f) : graphFKCoupling M (fun _ => K) g f = K' (.inl (e f)) := by
    have h := orderedSquareQuarterIter_strength_cutoff (2*j) M q K g (e' f)
    have ha := hZF (src f)
    have hb' := hZF (dst f)
    have hxS := hFit (src f)
    have hxD := hFit (dst f)
    have hc : c.weight (e f) = graphFKCoupling M (fun _ => K) g (e f) := by
      rcases hInc f with hi|hi
      · rw [hi.1] at ha hxS
        rw [hi.2] at hb' hxD
        exact c.agree _ (Or.inl ⟨⟨hxS,hxD⟩,ha,hb'⟩)
      · rw [hi.1] at ha hxS
        rw [hi.2] at hb' hxD
        exact c.agree _ (Or.inl ⟨⟨hxD,hxS⟩,hb',ha⟩)
    change _ = c.weight (e f)
    rw [hc]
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
    (orderedAnnulusLocalMask w c.carrier a) hInc ?_ ha
  intro f hf
  have hs := hFit (src f)
  have hd := hFit (dst f)
  have hzs := hZF (src f)
  have hzd := hZF (dst f)
  rcases hInc f with hi|hi
  · rw [hi.1] at hs hzs
    rw [hi.2] at hd hzd
    rw [orderedAnnulusLocalMask_of_fit c.carrier a (e f) hs hd hzs hzd]
    exact hf
  · rw [hi.1] at hs hzs
    rw [hi.2] at hd hzd
    rw [orderedAnnulusLocalMask_of_fit c.carrier a (e f) hd hs hzd hzs]
    exact hf

end TFIMCKG
