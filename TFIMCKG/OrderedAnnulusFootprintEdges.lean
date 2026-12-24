module
public import TFIMCKG.OrderedAnnulusLocalContactJoin
public import TFIMCKG.OrderedAnnulusPerimeterMetric

/-! Exact support of the localized physical contact observable and
disjointness of equally coloured footprint patches. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedAnnulusFootprintEdges (j M w p l d : ℕ) : Finset (OrderedSquareMeshEdge j M) :=
  orderedAnnulusLocalEdges (orderedAnnulusLocalFootprint j w p l d)

theorem orderedAnnulusInwardWindow_subset_footprint {j M w p l d z : ℕ}
    (hj : 0 < j) (hl : l < 2*j) (hw₀ : 1 < w) (hw : w ≤ j) (hz : z < w)
    (I₀ I₁ : Finset (Fin (M+1))) :
    let a := orderedAnnulusFaceOffset j p
    let b := orderedAnnulusFaceOffset j (p+l)
    let q₀ := orderedAnnulusFaceIndex j p
    let q₁ := orderedAnnulusFaceIndex j (p+l)
    let e₀ := orderedAnnulusInwardBond j q₀ a (Nat.mod_lt _ (by omega))
    let e₁ := orderedAnnulusInwardBond j q₁ b (Nat.mod_lt _ (by omega))
    orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e₀ I₀ ∪
      orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e₁ I₁ ⊆
      orderedAnnulusFootprintEdges j M w p l d := by
  intro a b q₀ q₁ e₀ e₁ e he
  let Z := orderedAnnulusLocalFootprint j w p l d
  have hLoc : orderedAnnulusLocalRouteSupport j w Z p l d z := orderedAnnulusLocalFootprint_route hj hl hw hz
  obtain ⟨hZ₀,hZ₁⟩ := orderedAnnulusLocalRouteSupport_endpoint Z hj hl hLoc
  have hCheck (e' : OrderedRectBond (2*j) (2*j)) (x y : OrderedRectSite (2*j) (2*j))
      (I : Finset (Fin (M+1)))
      (hx : Z x) (hy : Z y)
      (hi : (orderedRectBondSrc e' = x ∧ orderedRectBondDst e' = y) ∨
        (orderedRectBondDst e' = x ∧ orderedRectBondSrc e' = y))
      (he : e ∈ orderedMeshBridgeCells M _ e' I) :
      e ∈ orderedAnnulusFootprintEdges j M w p l d := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp he
    apply (orderedAnnulusLocalEdges_mem Z (.inl (e',t))).mpr
    change Z (orderedRectBondSrc e') ∧ Z (orderedRectBondDst e')
    rcases hi with ⟨hs,hd⟩|⟨hd,hs⟩
    · exact ⟨hs ▸ hx,hd ▸ hy⟩
    · exact ⟨hs ▸ hy,hd ▸ hx⟩
  rcases Finset.mem_union.mp he with ha|hb
  · exact hCheck e₀ _ _ _ (hZ₀ 0 (by omega)) (hZ₀ 1 hw₀)
      (orderedAnnulusInwardBond_incidence j q₀ a _) ha
  · exact hCheck e₁ _ _ _ (hZ₁ 0 (by omega)) (hZ₁ 1 hw₀)
      (orderedAnnulusInwardBond_incidence j q₁ b _) hb

theorem orderedAnnulusLocalContactJoin_support {j M w p l d z : ℕ}
    (hj : 0 < j) (hl : l < 2*j) (hw₀ : 1 < w) (hw : w ≤ j) (hz : z < w)
    (I₀ I₁ : Finset (Fin (M+1))) (U T : OrderedSquareMeshVertex j M → Prop) :
    let a := orderedAnnulusFaceOffset j p
    let b := orderedAnnulusFaceOffset j (p+l)
    let q₀ := orderedAnnulusFaceIndex j p
    let q₁ := orderedAnnulusFaceIndex j (p+l)
    let e₀ := orderedAnnulusInwardBond j q₀ a (Nat.mod_lt _ (by omega))
    let e₁ := orderedAnnulusInwardBond j q₁ b (Nat.mod_lt _ (by omega))
    let add := orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e₀ I₀ ∪
      orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e₁ I₁
    orderedFKEventSupport (orderedAnnulusFootprintEdges j M w p l d)
      (fun a' => ∃ v v', U v ∧ T v' ∧
        fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst)
          (orderedAnnulusLocalContactMask w (orderedAnnulusLocalFootprint j w p l d) add a') v v') := by
  intro a b q₀ q₁ e₀ e₁ add
  exact orderedAnnulusLocalContact_hasSupport w _ add
    (orderedAnnulusInwardWindow_subset_footprint hj hl hw₀ hw hz I₀ I₁) U T

theorem orderedAnnulusSiteNear_mono {L r r' : ℕ} {x y : OrderedRectSite L L}
    (h : r ≤ r') (h' : orderedAnnulusSiteNear r x y) :
    orderedAnnulusSiteNear r' x y := by
  unfold orderedAnnulusSiteNear at *
  omega

theorem orderedAnnulusFootprint_overlap_distance {j M w l l' d R p q : ℕ}
    (hpq : p < q) (hq : q < 8*j) (hR : 2*R < 2*j)
    (h₀ : l+w+d ≤ R) (h₁ : l'+w+d ≤ R)
    (hO : ∃ e, e ∈ orderedAnnulusFootprintEdges j M w p l d ∧ e ∈ orderedAnnulusFootprintEdges j M w q l' d) :
    q-p ≤ 4*R ∨ 8*j-(q-p) ≤ 4*R := by
  obtain ⟨e,he,he'⟩ := hO
  have x := (orderedAnnulusLocalEdges_mem (orderedAnnulusLocalFootprint j w p l d) e).mp he
  have y := (orderedAnnulusLocalEdges_mem (orderedAnnulusLocalFootprint j w q l' d) e).mp he'
  have hNear : orderedAnnulusSiteNear (2*R) (orderedAnnulusLocalCenter j p) (orderedAnnulusLocalCenter j q) := by
    rw [show 2*R=R+R by omega]
    exact orderedAnnulusSiteNear_triangle (orderedAnnulusSiteNear_mono h₀ x.1)
      (orderedAnnulusSiteNear_symm (orderedAnnulusSiteNear_mono h₁ y.1))
  have h := orderedAnnulusCenters_cyclic_le hpq hq hR hNear
  omega

theorem orderedAnnulusFootprint_sameColor_disjoint {j M w d R : ℕ}
    (hR : 2*R < 2*j) (length : Fin (2*(4*j)) → ℕ)
    (hL : ∀ p, length p + w + d ≤ R)
    {p q : Fin (2*(4*j))} (hpq : p ≠ q)
    (hc : orderedAnnulusPatchColor (4*j) (2*R) p = orderedAnnulusPatchColor (4*j) (2*R) q) :
    Disjoint (orderedAnnulusFootprintEdges j M w p.val (length p) d)
      (orderedAnnulusFootprintEdges j M w q.val (length q) d) := by
  apply orderedAnnulusPatchColor_disjoint (by omega : 2*(2*R) < 4*j)
    (fun i => orderedAnnulusFootprintEdges j M w i.val (length i) d) _ hpq hc
  intro p q hpq he
  have h := orderedAnnulusFootprint_overlap_distance hpq (by have := q.isLt; omega)
    hR (hL p) (hL q) he
  omega

end TFIMCKG
