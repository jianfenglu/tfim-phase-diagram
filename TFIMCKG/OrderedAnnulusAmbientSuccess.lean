module
public import TFIMCKG.OrderedAnnulusAmbientContact
public import TFIMCKG.OrderedAnnulusMeasuredContacts

/-! A successful short annular trial already joins the actual old
cluster representatives in the *next exposed graph*. No path
through the still-unexposed core is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedAnnulusInset_radius_gt {j w : ℕ} (u : OrderedRectSite (2*j) (2*j))
    (hw : w ≤ j) (h : orderedAnnulusInset j w (u.1.val,u.2.val)) :
    j-w < orderedAnnulusSiteRadius (j,j) u := by
  unfold orderedAnnulusInset orderedAnnulusSiteRadius at *
  omega

theorem orderedAnnulusSiteRadius_turn {j : ℕ} (u : OrderedRectSite (2*j) (2*j)) :
    orderedAnnulusSiteRadius (j,j) (orderedSquareQuarterSites (2*j) u) =
      orderedAnnulusSiteRadius (j,j) u := by
  rcases u with ⟨x,y⟩
  change max (max (y.rev.val-j) (j-y.rev.val)) (max (x.val-j) (j-x.val)) =
    max (max (x.val-j) (j-x.val)) (max (y.val-j) (j-y.val))
  simp only [Fin.val_rev]
  have hY := y.isLt
  omega

theorem orderedAnnulusSiteRadius_iter {j : ℕ} (q : ℕ) (u : OrderedRectSite (2*j) (2*j)) :
    orderedAnnulusSiteRadius (j,j) (orderedIterateEmbedding (orderedSquareQuarterSites (2*j)).toEmbedding q u) =
      orderedAnnulusSiteRadius (j,j) u := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change orderedAnnulusSiteRadius (j,j) (orderedSquareQuarterSites (2*j)
      (orderedIterateEmbedding (orderedSquareQuarterSites (2*j)).toEmbedding q u)) = _
    rw [orderedAnnulusSiteRadius_turn,ih]

theorem orderedAnnulusFaceSite_radius_ge {j q x y : ℕ} (hy : y ≤ 2*j) :
    j-y ≤ orderedAnnulusSiteRadius (j,j) (orderedAnnulusFaceSite j q x y) := by
  unfold orderedAnnulusFaceSite
  rw [orderedAnnulusSiteRadius_iter]
  change j-y ≤ max _ (max (((Fin.ofNat (2*j+1) y).val)-j) (j-(Fin.ofNat (2*j+1) y).val))
  have hs : (Fin.ofNat (2*j+1) y).val = y := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hy)
  rw [hs]
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem orderedAnnulusLocalContactMask_nextRegion {j w M q q' x x' : ℕ}
    (hx : x<2*j) (hx' : x'<2*j) (hw₀ : 1<w) (hw : w≤j)
    (Z : OrderedRectSite (2*j) (2*j) → Prop) (I J : Finset (Fin (M+1)))
    (a : OrderedSquareMeshEdge j M → Bool) (e : OrderedSquareMeshEdge j M)
    (he : orderedAnnulusLocalContactMask w Z
      (orderedMeshBridgeCells M _ (orderedAnnulusInwardBond j q x hx) I ∪
        orderedMeshBridgeCells M _ (orderedAnnulusInwardBond j q' x' hx') J) a e = true) :
    a e=true ∧ j-w ≤ orderedAnnulusSiteRadius (j,j) (graphFKSrc orderedRectBondSrc e).1 ∧
      j-w ≤ orderedAnnulusSiteRadius (j,j) (graphFKDst orderedRectBondDst e).1 := by
  unfold orderedAnnulusLocalContactMask at he
  rcases Bool.or_eq_true_iff.mp he with h|h
  · unfold orderedAnnulusLocalMask orderedAnnulusMeshMask at h
    have ha := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    have hI := of_decide_eq_true ha.2
    exact ⟨ha.1,(orderedAnnulusInset_radius_gt _ hw hI.1).le,
      (orderedAnnulusInset_radius_gt _ hw hI.2).le⟩
  · obtain ⟨ha,hm⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨ha,?_⟩
    have hIn (z q₁ : ℕ) (hz : z<2*j) (U : Finset (Fin (M+1)))
        (hU : e∈orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j))
          (orderedAnnulusInwardBond j q₁ z hz) U) :
        j-w ≤ orderedAnnulusSiteRadius (j,j) (graphFKSrc orderedRectBondSrc e).1 ∧
        j-w ≤ orderedAnnulusSiteRadius (j,j) (graphFKDst orderedRectBondDst e).1 := by
      obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hU
      let f := orderedAnnulusInwardBond j q₁ z hz
      have h₀ : j-w ≤ orderedAnnulusSiteRadius (j,j) (orderedAnnulusFaceSite j q₁ z 0) :=
        (by omega : j-w ≤ j-0).trans (orderedAnnulusFaceSite_radius_ge (by omega))
      have h₁ : j-w ≤ orderedAnnulusSiteRadius (j,j) (orderedAnnulusFaceSite j q₁ z 1) :=
        (by omega : j-w ≤ j-1).trans (orderedAnnulusFaceSite_radius_ge (by omega))
      change j-w ≤ orderedAnnulusSiteRadius (j,j) (orderedRectBondSrc f) ∧
        j-w ≤ orderedAnnulusSiteRadius (j,j) (orderedRectBondDst f)
      rcases orderedAnnulusInwardBond_incidence j q₁ z hz with ⟨hs,hd⟩|⟨hd,hs⟩
      · change orderedRectBondSrc f = _ at hs
        change orderedRectBondDst f = _ at hd
        rw [hs,hd]
        exact ⟨h₀,h₁⟩
      · change orderedRectBondSrc f = _ at hs
        change orderedRectBondDst f = _ at hd
        rw [hs,hd]
        exact ⟨h₁,h₀⟩
    rcases Finset.mem_union.mp (of_decide_eq_true hm) with he|he
    · exact hIn x q hx I he
    · exact hIn x' q' hx' J he

theorem orderedAnnulusAmbient_join_next {N H cx cy j w M q q' x x' : ℕ}
    (F : OrderedAnnulusFit N H cx cy j)
    (hx : x<2*j) (hx' : x'<2*j) (hw₀ : 1<w) (hw : w≤j)
    (Z : OrderedRectSite (2*j) (2*j) → Prop) (I J : Finset (Fin (M+1)))
    (a : OrderedAnnulusRectEdge N H M → Bool) (u v : OrderedSquareMeshVertex j M)
    (h : fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedAnnulusLocalContactMask w Z
      (orderedMeshBridgeCells M _ (orderedAnnulusInwardBond j q x hx) I ∪
        orderedMeshBridgeCells M _ (orderedAnnulusInwardBond j q' x' hx') J)
        (a ∘ orderedAnnulusAmbientBonds M F)) u v) :
    fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
      (orderedAnnulusRegionMask (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
        (fun z => j-w ≤ orderedAnnulusSiteRadius (cx,cy) z.1) a)
      (orderedAnnulusAmbientSites M F u) (orderedAnnulusAmbientSites M F v) := by
  apply orderedIntrinsicConnected_map_forward (orderedAnnulusAmbientSites M F)
    (orderedAnnulusAmbientBonds M F) _ _ _ _ _ _ (orderedAnnulusAmbient_incidence M F) _ h
  intro e he
  obtain ⟨ha,hs,hd⟩ := orderedAnnulusLocalContactMask_nextRegion hx hx' hw₀ hw Z I J _ e he
  obtain ⟨hs',hd'⟩ := orderedAnnulusAmbient_incidence M F e
  have h₁ : j-w ≤ orderedAnnulusSiteRadius (cx,cy)
      (graphFKSrc orderedRectBondSrc (orderedAnnulusAmbientBonds M F e)).1 := by
    rw [← hs',orderedAnnulusAmbient_radius]
    exact hs
  have h₂ : j-w ≤ orderedAnnulusSiteRadius (cx,cy)
      (graphFKDst orderedRectBondDst (orderedAnnulusAmbientBonds M F e)).1 := by
    rw [← hd',orderedAnnulusAmbient_radius]
    exact hd
  have hA : a (orderedAnnulusAmbientBonds M F e)=true := ha
  simp [orderedAnnulusRegionMask,hA,h₁,h₂]

end TFIMCKG
