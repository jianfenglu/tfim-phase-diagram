module
public import TFIMCKG.OrderedAnnulusFourFaceEndpoint

/-! Each actual outgoing window event reads just the old regional
profile, and its clear rod belongs to an active FK label there. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

def orderedAnnulusOutSource (B j a b : ℕ) : OrderedRectSite (2*B) (B-j) → Prop :=
  (· ∈ orderedRectBottomSources (orderedRectFaceInterval (orderedAnnulusFaceLeft B j a b) a))

def orderedAnnulusOutTarget (B n j : ℕ) : OrderedRectSite (2*B) (B-j) → Prop :=
  (· ∈ orderedRectRowBand (n-j) 0 (2*B+1))

def orderedAnnulusFaceTest (B n j M a : ℕ) (hB : j≤B) (p : Fin 4 × ℕ)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool) : Prop :=
  orderedMeshFaceArmAsCross orderedRectBondSrc orderedRectBondDst
    (orderedAnnulusOutSource B j a p.2) (orderedAnnulusOutTarget B n j)
      (w ∘ orderedAnnulusOutgoingBonds B j M (orderedAnnulusFaceRotation p.1) hB)

theorem orderedAnnulusFaceTest_profile (B n j M a : ℕ) (hB : j≤B) (p : Fin 4 × ℕ)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool) :
    let s := graphFKSrc (M:=M) (@orderedRectBondSrc (2*B) (2*B))
    let d := graphFKDst (M:=M) (@orderedRectBondDst (2*B) (2*B))
    let R := fun u : OrderedAnnulusRectVertex (2*B) (2*B) M => j≤orderedAnnulusSiteRadius (B,B) u.1
    orderedAnnulusFaceTest B n j M a hB p (orderedAnnulusRegionMask s d R w) ↔
    orderedAnnulusFaceTest B n j M a hB p w := by
  dsimp only
  let q := orderedAnnulusFaceRotation p.1
  let v := orderedAnnulusOutgoingSites B j M q hB
  let e := orderedAnnulusOutgoingBonds B j M q hB
  have hm := orderedAnnulusFace_profile_det_unordered v e
    (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
    (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
    (fun u => j≤orderedAnnulusSiteRadius (B,B) u.1)
    (orderedAnnulusOutgoing_incidence B j M q hB) (by
      intro z
      rw [show orderedAnnulusSiteRadius (B,B) (v z).1 =
        max (max (z.1.1.val-B) (B-z.1.1.val)) (j+z.1.2.val) from orderedAnnulusOutgoing_radius B j M q hB z]
      omega) w
  rw [orderedAnnulusDecodeProfile_actual] at hm
  unfold orderedAnnulusFaceTest
  rw [show _ ∘ orderedAnnulusOutgoingBonds B j M (orderedAnnulusFaceRotation p.1) hB =
    w ∘ orderedAnnulusOutgoingBonds B j M (orderedAnnulusFaceRotation p.1) hB from hm]

theorem orderedAnnulusFullContacts_insert {Q : Type*} (j M : ℕ)
    (L : ℕ × Fin (M+1) → Q) (C : Finset Q) (p : ℕ) (k : Q)
    (hp : p<8*j) (hC : k∈C) (hh : 0<orderedAnnulusFaceOffset j p)
    (hL : ∀ u, L (p,u)=k) : (p,k)∈orderedAnnulusFullContacts j M L C := by
  unfold orderedAnnulusFullContacts
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp,hC⟩,hh,hL⟩

theorem orderedAnnulusFaceTest_witness (B n j M a : ℕ) (hn : j<n) (hB : j≤B)
    (ha : 0<a) (q : Fin 4) (b : ℕ) (hb : 0<b) (hf : b+a≤2*j)
    (w : OrderedAnnulusRectEdge (2*B) (2*B) M → Bool)
    (hTest : orderedAnnulusFaceTest B n j M a hB (q,b) w) :
    let s := graphFKSrc (M:=M) (@orderedRectBondSrc (2*B) (2*B))
    let d := graphFKDst (M:=M) (@orderedRectBondDst (2*B) (2*B))
    let R := fun u : OrderedAnnulusRectVertex (2*B) (2*B) M => j≤orderedAnnulusSiteRadius (B,B) u.1
    let S := fun u : OrderedAnnulusRectVertex (2*B) (2*B) M => orderedAnnulusSiteRadius (B,B) u.1=n
    let F := fun u : OrderedAnnulusRectVertex (2*B) (2*B) M => orderedAnnulusNoncorner (B,B) j u.1
    let m := orderedAnnulusRegionMask s d R w
    let fit := orderedAnnulusCenteredFit B j hB
    let Labels := orderedAnnulusAmbientClockLabels fit m
    let Active := orderedAnnulusActiveLabels s d m S F
    ∃ t, b≤t ∧ t<b+a ∧ ∃ k, (2*j*q.val+t,k) ∈ orderedAnnulusFullContacts j M Labels Active := by
  dsimp only
  let q' := orderedAnnulusFaceRotation q
  let v := orderedAnnulusOutgoingSites B j M q' hB
  let e := orderedAnnulusOutgoingBonds B j M q' hB
  let fit := orderedAnnulusCenteredFit B j hB
  let s := graphFKSrc (M:=M) (@orderedRectBondSrc (2*B) (2*B))
  let d := graphFKDst (M:=M) (@orderedRectBondDst (2*B) (2*B))
  let R := fun u : OrderedAnnulusRectVertex (2*B) (2*B) M => j≤orderedAnnulusSiteRadius (B,B) u.1
  let S := fun u : OrderedAnnulusRectVertex (2*B) (2*B) M => orderedAnnulusSiteRadius (B,B) u.1=n
  let F := fun u : OrderedAnnulusRectVertex (2*B) (2*B) M => orderedAnnulusNoncorner (B,B) j u.1
  let m := orderedAnnulusRegionMask s d R w
  have hRv (z : GraphFKVertex (OrderedRectSite (2*B) (B-j)) M) : R (v z) := by
    unfold R v
    rw [orderedAnnulusOutgoing_radius]
    omega
  have hFx (x : OrderedRectSite (2*B) (B-j)) (hx : orderedAnnulusOutSource B j a b x) : F (v (x,0)) := by
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hx
    have hx₂ : x.2.val=0 := by rw [← he]; rfl
    have hx₁ : x.1.val=u.val := by rw [← he]; rfl
    have hxB := (Finset.mem_filter.mp hu).2
    obtain ⟨ht,ht',hEq⟩ := orderedAnnulusFaceWindow_reverse B j a b x.1.val hB ha hb hf (hx₁ ▸ hxB)
    let t := B+j-x.1.val
    have hh : t<2*j := by omega
    have hEnd := orderedAnnulusFourFace_endpoint B j M hB q x hx₂ t hh hEq 0
    rw [show v (x,0)=_ from hEnd]
    exact orderedAnnulusFourFace_noncorner B j M hB q t (by omega) hh 0
  have hTarget (y : GraphFKVertex (OrderedRectSite (2*B) (B-j)) M)
      (hy : orderedAnnulusOutTarget B n j y.1) : n≤orderedAnnulusSiteRadius (B,B) (v y).1 := by
    unfold v
    rw [orderedAnnulusOutgoing_radius]
    have hw := (Finset.mem_filter.mp hy).2.1
    omega
  obtain ⟨x,hx,hClear,z,hz,hConn⟩ := orderedAnnulusGoodFace_active_unordered (B,B) j n hn
    orderedRectBondSrc orderedRectBondDst v e (orderedAnnulusOutgoing_incidence B j M q' hB)
    hRv (orderedAnnulusOutgoing_rod B j M q' hB) _ _ hFx hTarget w hTest
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hx
  have hx₂ : x.2.val=0 := by rw [← he]; rfl
  have hx₁ : x.1.val=u.val := by rw [← he]; rfl
  have hxB := (Finset.mem_filter.mp hu).2
  obtain ⟨ht,ht',hEq⟩ := orderedAnnulusFaceWindow_reverse B j a b x.1.val hB ha hb hf (hx₁ ▸ hxB)
  let t := B+j-x.1.val
  let p := 2*j*q.val+t
  have htJ : t<2*j := by omega
  have hEnd (u : Fin (M+1)) := orderedAnnulusFourFace_endpoint B j M hB q x hx₂ t htJ hEq u
  have hClear' : orderedMeshClearColumn m (v (x,0)).1 := by
    intro u
    change m (.inr ((v (x,0)).1,u))=true
    have hR₀ : j≤orderedAnnulusSiteRadius (B,B) (v (x,0)).1 := hRv (x,0)
    simp [m,s,d,R,orderedAnnulusRegionMask,graphFKSrc,graphFKDst,hClear u,hR₀]
  let Q := fkClusterSetoid s d m
  let k := Quotient.mk Q (v (x,0))
  have hi : k ∈ orderedAnnulusActiveLabels s d m S F :=
    (orderedAnnulusActiveLabels_mem s d m S F k).mpr
      ⟨z,v (x,0),hz,hFx x hx,Relation.EqvGen.symm _ _ hConn,Quotient.sound (Relation.EqvGen.symm _ _ hConn)⟩
  have hFull (u : Fin (M+1)) :
      orderedAnnulusAmbientClockLabels fit m (p,u)=k := by
    unfold orderedAnnulusAmbientClockLabels
    change Quotient.mk Q (orderedAnnulusAmbientClockVertex M fit p u) = k
    rw [← hEnd u]
    unfold k
    have hfst : (v (x,u)).1 = (v (x,0)).1 := by
      unfold v orderedAnnulusOutgoingSites
      simp only [Function.Embedding.trans_apply,orderedAnnulusTurn_fst]
      rfl
    have htime : (v (x,u)).2 = u := by
      unfold v orderedAnnulusOutgoingSites
      simp only [Function.Embedding.trans_apply]
      change (orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*B) M).toEmbedding q'
        ((orderedRectTranslateSites (x₀:=0) (y₀:=B+j) (by omega) (by omega)) x,u)).2=u
      rw [orderedSquareQuarterIter_meshSites_time]
    have h0time : (v (x,0)).2 = 0 := by
      unfold v orderedAnnulusOutgoingSites
      simp only [Function.Embedding.trans_apply]
      change (orderedIterateEmbedding (orderedSquareQuarterMeshSites (2*B) M).toEmbedding q'
        ((orderedRectTranslateSites (x₀:=0) (y₀:=B+j) (by omega) (by omega)) x,0)).2=0
      rw [orderedSquareQuarterIter_meshSites_time]
    have hConn' := orderedMeshClearColumn_seam orderedRectBondSrc orderedRectBondDst m _ hClear' u
    exact Quotient.sound (by
      rw [show v (x,u)=((v (x,0)).1,u) from Prod.ext hfst htime,
          show v (x,0)=((v (x,0)).1,0) from Prod.ext rfl h0time]
      exact Relation.EqvGen.symm _ _ hConn')
  refine ⟨t,ht,ht',k,?_⟩
  apply orderedAnnulusFullContacts_insert j M _ _ p k _ hi _ hFull
  · have hq := q.isLt
    change p<8*j
    unfold p
    have hm : 2*j*q.val ≤ 2*j*3 := Nat.mul_le_mul_left _ (by omega)
    omega
  · change 0 < (2*j*q.val+t)%(2*j)
    rw [show 2*j*q.val+t=t+2*j*q.val by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt htJ]
    omega

end TFIMCKG
