module
public import TFIMCKG.OrderedAnnulusContactUniform

/-! Actual annular trial variables are fresh relative to the
frontier exposure: neither inlet windows nor inset rods/bonds are
edges whose two spatial endpoints were already exposed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedAnnulusSpatialInterior {j : ℕ} (u : OrderedRectSite (2*j) (2*j)) : Prop :=
  0 < u.1.val ∧ u.1.val < 2*j ∧ 0 < u.2.val ∧ u.2.val < 2*j

def orderedAnnulusFrontierOld {j M : ℕ} (e : OrderedSquareMeshEdge j M) : Prop :=
  ¬ orderedAnnulusSpatialInterior (graphFKSrc orderedRectBondSrc e).1 ∧
  ¬ orderedAnnulusSpatialInterior (graphFKDst orderedRectBondDst e).1

def orderedAnnulusFrontierProfile (j M : ℕ) (a : OrderedSquareMeshEdge j M → Bool) :
    {e : OrderedSquareMeshEdge j M // orderedAnnulusFrontierOld e} → Bool :=
  fun e => a e.val

theorem orderedAnnulusFrontierFiber_unread {j M : ℕ} (e : OrderedSquareMeshEdge j M)
    (h : ¬orderedAnnulusFrontierOld e)
    (x : {f : OrderedSquareMeshEdge j M // orderedAnnulusFrontierOld f} → Bool) :
    orderedFKDoesNotRead (fun a => orderedAnnulusFrontierProfile j M a = x) e := by
  intro a c
  have hEq : orderedAnnulusFrontierProfile j M
      (@Function.update _ _ (fun u v => Classical.propDecidable (u=v)) a e c) =
      orderedAnnulusFrontierProfile j M a := by
    funext f
    have hNe : f.val ≠ e := fun HH => h (HH ▸ f.property)
    exact @Function.update_of_ne _ _ (fun u v => Classical.propDecidable (u=v)) _ _ hNe c a
  change (orderedAnnulusFrontierProfile j M
    (@Function.update _ _ (fun u v => Classical.propDecidable (u=v)) a e c) = x) ↔
    orderedAnnulusFrontierProfile j M a = x
  simp [hEq]

theorem orderedAnnulusFreshRead_subset_broad {j M w : ℕ}
    (Z : OrderedRectSite (2*j) (2*j) → Prop)
    (add : Finset (OrderedSquareMeshEdge j M)) (ha : add ⊆ orderedAnnulusLocalEdges Z) :
    orderedAnnulusFreshRead w Z add ⊆ orderedAnnulusLocalEdges Z := by
  intro e he
  rcases (orderedAnnulusFreshRead_mem w Z add e).mp he with h|h
  · exact (orderedAnnulusLocalEdges_mem Z e).mpr h.2
  · exact ha h

theorem orderedAnnulusCore_not_old {j M w : ℕ}
    (Z : OrderedRectSite (2*j) (2*j) → Prop) (e : OrderedSquareMeshEdge j M)
    (h : orderedAnnulusEdgeCore w Z e) : ¬orderedAnnulusFrontierOld e := by
  intro hh
  exact hh.1 ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2.1,h.1.1.2.2.2.1⟩

theorem orderedAnnulusInwardWindow_not_old {j M w q x : ℕ}
    (hx₀ : 0 < x) (hx₁ : x < 2*j) (hw₀ : 1 < w) (hw : w ≤ j)
    (I : Finset (Fin (M+1))) (e : OrderedSquareMeshEdge j M)
    (he : e ∈ orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j))
      (orderedAnnulusInwardBond j q x hx₁) I) : ¬orderedAnnulusFrontierOld e := by
  let f := orderedAnnulusInwardBond j q x hx₁
  obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp he
  have hF := orderedAnnulusFreshColumn_fit (j:=j) (M:=M) (w:=w) (q:=q) hx₀ hx₁ hw₀ hw
  have hN : orderedAnnulusSpatialInterior (orderedAnnulusFaceSite j q x 1) :=
    ⟨hF.1,hF.2.1,hF.2.2.1,hF.2.2.2.1⟩
  have hF := orderedAnnulusInwardBond_incidence j q x hx₁
  intro h
  change ¬orderedAnnulusSpatialInterior (orderedRectBondSrc f) ∧
    ¬orderedAnnulusSpatialInterior (orderedRectBondDst f) at h
  rcases hF with ⟨_,hf⟩|⟨_,hf⟩
  · exact h.2 (by unfold f; rw [hf]; exact hN)
  · exact h.1 (by unfold f; rw [hf]; exact hN)

theorem orderedAnnulusContactFreshRead_unread {j M w p l d : ℕ}
    (hj : 0 < j) (hp₀ : 0 < orderedAnnulusFaceOffset j p)
    (hp₁ : 0 < orderedAnnulusFaceOffset j (p+l))
    (hw₀ : 1 < w) (hw : w ≤ j)
    (I₀ I₁ : Finset (Fin (M+1))) :
    let a := orderedAnnulusFaceOffset j p
    let b := orderedAnnulusFaceOffset j (p+l)
    let q₀ := orderedAnnulusFaceIndex j p
    let q₁ := orderedAnnulusFaceIndex j (p+l)
    let e₀ := orderedAnnulusInwardBond j q₀ a (Nat.mod_lt _ (by omega))
    let e₁ := orderedAnnulusInwardBond j q₁ b (Nat.mod_lt _ (by omega))
    let add := orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e₀ I₀ ∪
      orderedMeshBridgeCells M (OrderedRectSite (2*j) (2*j)) e₁ I₁
    ∀ e ∈ orderedAnnulusFreshRead w (orderedAnnulusLocalFootprint j w p l d) add,
      ∀ x, orderedFKDoesNotRead (fun a => orderedAnnulusFrontierProfile j M a=x) e := by
  intro a b q₀ q₁ e₀ e₁ add e he x
  apply orderedAnnulusFrontierFiber_unread
  rcases (orderedAnnulusFreshRead_mem _ _ _ _).mp he with hh|hh
  · exact orderedAnnulusCore_not_old _ _ hh
  · rcases Finset.mem_union.mp hh with h|h
    · exact orderedAnnulusInwardWindow_not_old (q:=q₀) hp₀ (Nat.mod_lt _ (by omega)) hw₀ hw I₀ e h
    · exact orderedAnnulusInwardWindow_not_old (q:=q₁) hp₁ (Nat.mod_lt _ (by omega)) hw₀ hw I₁ e h

end TFIMCKG
