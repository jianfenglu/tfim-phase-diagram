module
public import TFIMCKG.OrderedAnnulusPhysicalTurn

/-! An exact conditional reference rate on each literal face of the
inset annulus. The patch and its path are quarter-turned, not the
exterior configuration; exterior couplings therefore remain arbitrary. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
set_option maxHeartbeats 650000

local instance (priority := high) orderedAnnulusRotatedEdgeDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

def orderedIterateEmbedding {X : Type*} (e : X ↪ X) : ℕ → X ↪ X
  | 0 => Function.Embedding.refl X
  | q+1 => (orderedIterateEmbedding e q).trans e

theorem orderedSquareQuarterIter_inset {j w M : ℕ} (q : ℕ) (u : OrderedSquareMeshVertex j M)
    (hu : orderedAnnulusInset j w (u.1.1.val,u.1.2.val)) :
    let z := orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q u
    orderedAnnulusInset j w (z.1.1.val,z.1.2.val) := by
  induction q with
  | zero => exact hu
  | succ q ih =>
    let z := orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q u
    change orderedAnnulusInset j w
      (((orderedSquareQuarterMeshSites (2*j) M) z).1.1.val,
        ((orderedSquareQuarterMeshSites (2*j) M) z).1.2.val)
    rw [(orderedSquareQuarterMesh_coordinates j M z).1]
    exact orderedAnnulusTurn_inset ih

theorem orderedSquareQuarterIter_incidence (L M q : ℕ) (f : OrderedAnnulusRectEdge L L M) :
    let e := orderedIterateEmbedding (orderedSquareQuarterMeshBonds L M).toEmbedding q
    let v := orderedIterateEmbedding (orderedSquareQuarterMeshSites L M).toEmbedding q
    (v (graphFKSrc orderedRectBondSrc f) = graphFKSrc orderedRectBondSrc (e f) ∧
      v (graphFKDst orderedRectBondDst f) = graphFKDst orderedRectBondDst (e f)) ∨
    (v (graphFKSrc orderedRectBondSrc f) = graphFKDst orderedRectBondDst (e f) ∧
      v (graphFKDst orderedRectBondDst f) = graphFKSrc orderedRectBondSrc (e f)) := by
  induction q with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ q ih =>
    simp only [orderedIterateEmbedding,Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
    have h := orderedSquareQuarterMesh_incidence L M
      (orderedIterateEmbedding (orderedSquareQuarterMeshBonds L M).toEmbedding q f)
    rcases ih with h₀|h₀
    all_goals
      rw [h₀.1,h₀.2]
      rcases h with h|h
      all_goals first
        | exact Or.inl ⟨h.1,h.2⟩
        | exact Or.inr ⟨h.1,h.2⟩
        | exact Or.inl ⟨h.2,h.1⟩
        | exact Or.inr ⟨h.2,h.1⟩

private theorem orderedSquareQuarterIter_strength (L M q : ℕ) (K g : ℝ) (f : OrderedAnnulusRectEdge L L M) :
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

theorem orderedIntrinsicConnected_map_forward_unordered {V W E F : Type*}
    (v : V → W) (f : E → F) (s d : E → V) (S D : F → W)
    (u : E → Bool) (w : F → Bool)
    (hInc : ∀ e, (v (s e) = S (f e) ∧ v (d e) = D (f e)) ∨
      (v (s e) = D (f e) ∧ v (d e) = S (f e)))
    (hOpen : ∀ e, u e = true → w (f e) = true)
    {x y : V} (hc : fkIntrinsicConnected s d u x y) : fkIntrinsicConnected S D w (v x) (v y) := by
  induction hc with
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ h₁ h₂ => exact Relation.EqvGen.trans _ _ _ h₁ h₂
  | rel x y he =>
    obtain ⟨e,he,rfl,rfl⟩ := he
    rcases hInc e with h|h
    · exact Relation.EqvGen.rel _ _ ⟨f e,hOpen e he,h.1.symm,h.2.symm⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨f e,hOpen e he,h.2.symm,h.1.symm⟩)

/-- The same free reference graph fits at each rotated position. -/
theorem orderedAnnulusRotatedPatch_embedded_rate {j w n h M x y : ℕ}
    {G : Type*} [Fintype G] (hx₀ : 0 < x) (hy₀ : 0 < y)
    (hx : x+n < 2*j) (hy : y+h < w) (hw : w ≤ j)
    (hx' : x+n ≤ 2*j) (hy' : y+h ≤ 2*j) (q : ℕ)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (s d : G → OrderedSquareMeshVertex j M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d) (orderedAnnulusRectStrength (2*j) (2*j) M K g J)) b)
    (u v : OrderedAnnulusRectVertex n h M) :
    let R := orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*j) M).toEmbedding q
    orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (@orderedRectBondSrc n h)) (graphFKDst (@orderedRectBondDst n h))
        (graphFKCoupling M (fun _ => K) g))
      (fun a => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) a u v) ≤
    orderedFKWeightedEvent
      (fun a => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusRectStrength (2*j) (2*j) M K g J) (a,b))
      (fun a => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusMeshMask w a)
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
    have h := orderedSquareQuarterIter_strength (2*j) M q K g (e' f)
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
    (orderedAnnulusMeshMask w a) hInc ?_ ha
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
  have hs := hFit (src f)
  have hd := hFit (dst f)
  rcases hInc f with hi|hi
  · rw [hi.1] at hs
    rw [hi.2] at hd
    rw [orderedAnnulusMeshMask_of_fit a (e f) hs hd]
    exact hf
  · rw [hi.1] at hs
    rw [hi.2] at hd
    rw [orderedAnnulusMeshMask_of_fit a (e f) hd hs]
    exact hf

end TFIMCKG
