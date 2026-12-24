module
public import TFIMCKG.OrderedAnnulusInsetFit

/-! Mesh events with literal support in the fresh inset annulus.
The weighted FK probabilities are still taken on the original
physical mesh with exact exterior law, not on the masked graph. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
set_option maxHeartbeats 500000

abbrev OrderedSquareMeshVertex (j M : ℕ) := OrderedAnnulusRectVertex (2*j) (2*j) M
abbrev OrderedSquareMeshEdge (j M : ℕ) := OrderedAnnulusRectEdge (2*j) (2*j) M

local instance (priority := high) orderedAnnulusSquareEdgeDecEq (n h M : ℕ) :
    DecidableEq (OrderedAnnulusRectEdge n h M) := Classical.decEq _

def orderedAnnulusMeshMask {j M : ℕ} (w : ℕ)
    (a : OrderedSquareMeshEdge j M → Bool) (e : OrderedSquareMeshEdge j M) : Bool :=
  let s := graphFKSrc orderedRectBondSrc e
  let d := graphFKDst orderedRectBondDst e
  a e && decide (orderedAnnulusInset j w (s.1.1.val,s.1.2.val) ∧
    orderedAnnulusInset j w (d.1.1.val,d.1.2.val))

theorem orderedAnnulusMeshMask_of_fit {j M w : ℕ}
    (a : OrderedSquareMeshEdge j M → Bool) (e : OrderedSquareMeshEdge j M)
    (hs : orderedAnnulusInset j w ((graphFKSrc orderedRectBondSrc e).1.1.val,
      (graphFKSrc orderedRectBondSrc e).1.2.val))
    (hd : orderedAnnulusInset j w ((graphFKDst orderedRectBondDst e).1.1.val,
      (graphFKDst orderedRectBondDst e).1.2.val)) :
    orderedAnnulusMeshMask w a e = a e := by
  unfold orderedAnnulusMeshMask
  simp [hs,hd]

private theorem orderedAnnulusBottomPatch_site_fit {j w n h M x y : ℕ}
    (hx₀ : 0 < x) (hy₀ : 0 < y) (hx : x+n < 2*j) (hy : y+h < w) (hw : w ≤ j)
    (hx' : x+n ≤ 2*j) (hy' : y+h ≤ 2*j) (u : OrderedAnnulusRectVertex n h M) :
    let z := orderedRectTranslateMeshSites M hx' hy' u
    orderedAnnulusInset j w (z.1.1.val,z.1.2.val) := by
  obtain ⟨⟨a,b⟩,t⟩ := u
  change orderedAnnulusInset j w (x+a.val,y+b.val)
  have ha := a.isLt
  have hb := b.isLt
  unfold orderedAnnulusInset
  omega

/-- A genuinely graph-restricted bottom strip in the original
conditional square. Its successful paths stay in the inset annulus,
not just in the large square, and have the free patch rate. -/
theorem orderedAnnulusBottomPatch_embedded_rate {j w n h M x y : ℕ}
    {G : Type*} [Fintype G] (hx₀ : 0 < x) (hy₀ : 0 < y)
    (hx : x+n < 2*j) (hy : y+h < w) (hw : w ≤ j)
    (hx' : x+n ≤ 2*j) (hy' : y+h ≤ 2*j)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (s d : G → OrderedSquareMeshVertex j M) (J : G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (b : G → Bool)
    (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight
      (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d) (orderedAnnulusRectStrength (2*j) (2*j) M K g J)) b)
    (u v : OrderedAnnulusRectVertex n h M) :
    orderedFKWeightedEvent
      (fkFreeBondMarginal (graphFKSrc (@orderedRectBondSrc n h)) (graphFKDst (@orderedRectBondDst n h))
        (graphFKCoupling M (fun _ => K) g))
      (fun a => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) a u v) ≤
    orderedFKWeightedEvent
      (fun a => fkBoundarySliceWeight (orderedAnnulusRectSrc s) (orderedAnnulusRectDst d)
        (orderedAnnulusRectStrength (2*j) (2*j) M K g J) (a,b))
      (fun a => fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (orderedAnnulusMeshMask w a)
        (orderedRectTranslateMeshSites M hx' hy' u) (orderedRectTranslateMeshSites M hx' hy' v)) := by
  let S := orderedAnnulusRectSrc s
  let D := orderedAnnulusRectDst d
  let K' := orderedAnnulusRectStrength (2*j) (2*j) M K g J
  let W := fun a => fkBoundarySliceWeight S D K' (a,b)
  let e := orderedRectTranslateMeshBonds M hx' hy'
  let z := orderedRectTranslateMeshSites M hx' hy'
  let A (a : OrderedAnnulusRectEdge n h M → Bool) :=
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) a u v
  have hA : ∀ ⦃a a'⦄, a ≤ a' → A a → A a' := by
    intro a a' ha
    exact fkIntrinsicConnected_mono ha
  have h := orderedAnnulusRect_translated_rate hx' hy' K g hK hg s d J hJ b hb A hA
  apply h.trans
  have hK' (f : OrderedSquareMeshEdge j M ⊕ G) : 0 ≤ K' f := by
    rcases f with f|f
    · exact graphFKCoupling_nonneg M _ _ hg (fun _ => hK) f
    · exact hJ f
  apply orderedFKWeightedEvent_mono W (fun a => fkFreeBondMarginal_nonneg S D K' hK' _)
  intro a ha
  have hi := orderedRectTranslateMesh_incidence M hx' hy'
  refine orderedIntrinsicConnected_map_forward z e _ _ _ _ (a ∘ e) (orderedAnnulusMeshMask w a)
    hi ?_ ha
  intro f hf
  have hs := orderedAnnulusBottomPatch_site_fit hx₀ hy₀ hx hy hw hx' hy'
    (graphFKSrc orderedRectBondSrc f)
  have hd := orderedAnnulusBottomPatch_site_fit hx₀ hy₀ hx hy hw hx' hy'
    (graphFKDst orderedRectBondDst f)
  rw [(hi f).1] at hs
  rw [(hi f).2] at hd
  rw [orderedAnnulusMeshMask_of_fit a (e f) hs hd]
  exact hf

end TFIMCKG
