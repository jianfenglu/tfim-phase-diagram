module
public import TFIMCKG.OrderedAnnulusRotatedFaceTransfer

/-! Charts of the physical outgoing rectangle for every side of
the same ambient square. The mesh clock is not rotated. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedAnnulusOutgoingSites (B j M q : ℕ) (hj : j≤B) :
    GraphFKVertex (OrderedRectSite (2*B) (B-j)) M ↪ OrderedAnnulusRectVertex (2*B) (2*B) M :=
  (orderedRectTranslateMeshSites M (x₀:=0) (y₀:=B+j) (by omega) (by omega)).trans
    (orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*B) M).toEmbedding q)

def orderedAnnulusOutgoingBonds (B j M q : ℕ) (hj : j≤B) :
    GraphFKEdge (OrderedRectSite (2*B) (B-j)) (OrderedRectBond (2*B) (B-j)) M ↪
      OrderedAnnulusRectEdge (2*B) (2*B) M :=
  (orderedRectTranslateMeshBonds M (x₀:=0) (y₀:=B+j) (by omega) (by omega)).trans
    (orderedIterateEmbedding (orderedSquareQuarterMeshBonds (2*B) M).toEmbedding q)

theorem orderedAnnulusOutgoing_incidence (B j M q : ℕ) (hj : j≤B)
    (f : GraphFKEdge (OrderedRectSite (2*B) (B-j)) (OrderedRectBond (2*B) (B-j)) M) :
    let v := orderedAnnulusOutgoingSites B j M q hj
    let e := orderedAnnulusOutgoingBonds B j M q hj
    (v (graphFKSrc orderedRectBondSrc f)=graphFKSrc orderedRectBondSrc (e f) ∧
      v (graphFKDst orderedRectBondDst f)=graphFKDst orderedRectBondDst (e f)) ∨
    (v (graphFKSrc orderedRectBondSrc f)=graphFKDst orderedRectBondDst (e f) ∧
      v (graphFKDst orderedRectBondDst f)=graphFKSrc orderedRectBondSrc (e f)) := by
  dsimp only
  unfold orderedAnnulusOutgoingSites orderedAnnulusOutgoingBonds
  simp only [Function.Embedding.trans_apply]
  let hx : 0+2*B≤2*B := by omega
  let hy : B+j+(B-j)≤2*B := by omega
  have h := orderedRectTranslateMesh_incidence M hx hy f
  rw [h.1,h.2]
  exact orderedSquareQuarterIter_incidence (2*B) M q _

theorem orderedAnnulusTurn_fst (B M q : ℕ) (z : OrderedAnnulusRectVertex (2*B) (2*B) M) :
  (orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*B) M).toEmbedding q z).1 =
    orderedIterateEmbedding (orderedSquareQuarterSites (2*B)).toEmbedding q z.1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [orderedIterateEmbedding,Function.Embedding.trans_apply]
    change orderedSquareQuarterSites _ ((orderedIterateEmbedding _ q z).1) = _
    rw [ih]
    rfl

theorem orderedAnnulusOutgoing_radius (B j M q : ℕ) (hj : j≤B)
    (z : GraphFKVertex (OrderedRectSite (2*B) (B-j)) M) :
    orderedAnnulusSiteRadius (B,B) (orderedAnnulusOutgoingSites B j M q hj z).1 =
      max (max (z.1.1.val-B) (B-z.1.1.val)) (j+z.1.2.val) := by
  unfold orderedAnnulusOutgoingSites
  simp only [Function.Embedding.trans_apply]
  rw [orderedAnnulusTurn_fst]
  change orderedAnnulusSiteRadius (B,B)
    (orderedIterateEmbedding (orderedSquareQuarterSites (2*B)).toEmbedding q
      (orderedRectTranslateSites (x₀:=0) (y₀:=B+j) (by omega) (by omega) z.1)) = _
  rw [orderedAnnulusSiteRadius_iter]
  unfold orderedAnnulusSiteRadius
  change max (max ((0+z.1.1.val)-B) (B-(0+z.1.1.val)))
    (max ((B+j+z.1.2.val)-B) (B-(B+j+z.1.2.val))) = _
  omega

theorem orderedAnnulusTurn_temporal (B M q : ℕ) (z : OrderedAnnulusRectVertex (2*B) (2*B) M) :
    orderedIterateEmbedding (orderedSquareQuarterMeshBonds (2*B) M).toEmbedding q (.inr z) =
      .inr (orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*B) M).toEmbedding q z) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [orderedIterateEmbedding,Function.Embedding.trans_apply,ih]
    rfl

theorem orderedAnnulusOutgoing_rod (B j M q : ℕ) (hj : j≤B)
    (x : OrderedRectSite (2*B) (B-j)) (t : Fin (M+1)) :
    orderedAnnulusOutgoingBonds B j M q hj (.inr (x,t)) =
      .inr ((orderedAnnulusOutgoingSites B j M q hj (x,0)).1,t) := by
  unfold orderedAnnulusOutgoingBonds orderedAnnulusOutgoingSites
  simp only [Function.Embedding.trans_apply]
  change orderedIterateEmbedding (orderedSquareQuarterMeshBonds (2*B) M).toEmbedding q
      (.inr (orderedRectTranslateMeshSites M (x₀:=0) (y₀:=B+j) (by omega) (by omega) (x,t))) = _
  rw [orderedAnnulusTurn_temporal]
  rw [orderedSquareQuarterIter_meshSites_time,orderedSquareQuarterIter_meshSites_time]
  rfl

theorem orderedAnnulusOutgoing_strength (B j M q : ℕ) (hj : j≤B) (K g : ℝ)
    (f : GraphFKEdge (OrderedRectSite (2*B) (B-j)) (OrderedRectBond (2*B) (B-j)) M) :
    graphFKCoupling M (fun _ => K) g f =
      graphFKCoupling M (fun _ => K) g (orderedAnnulusOutgoingBonds B j M q hj f) := by
  rcases f with ⟨b,t⟩|⟨x,t⟩
  · unfold orderedAnnulusOutgoingBonds
    simp only [Function.Embedding.trans_apply]
    change _ = graphFKCoupling M (fun _ => K) g
      (orderedIterateEmbedding (orderedSquareQuarterMeshBonds (2*B) M).toEmbedding q
        (.inl (orderedRectTranslateBonds (x₀:=0) (y₀:=B+j) (by omega) (by omega) b,t)))
    rw [orderedSquareQuarterIter_meshBond_inl]
    rfl
  · rw [orderedAnnulusOutgoing_rod]
    rfl

end TFIMCKG
