module
public import TFIMCKG.OrderedFKRectFaceChart

/-! A literal sequence of vertical lattice bonds completes an exposed
contact into a death-free bottom-column arm. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Fin.NatCast

theorem orderedRectFaceCorridor_complete {M n h d : ℕ}
    (hd : d ≤ h) (hPos : 0 < d) (x : Fin (n+1))
    (I : OrderedRectBond n h → Finset (Fin (M+1)))
    (w : GraphFKEdge (OrderedRectSite n h) (OrderedRectBond n h) M → Bool)
    (y : GraphFKVertex (OrderedRectSite n h) M)
    (hContact : ∀ t ∈ I (orderedRectFaceEntry hd hPos x),
      fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w
        (orderedRectFacePoint hd x,t) y)
    (hSuccess : orderedMeshCorridorSuccess (orderedRectFaceFreshSites hd x)
      (orderedRectFaceFreshBonds hd x) I w) :
    orderedMeshClearColumn w (orderedRectFaceBottom x) ∧
      fkIntrinsicConnected (graphFKSrc orderedRectBondSrc) (graphFKDst orderedRectBondDst) w
          (orderedRectFaceBottom x,0) y := by
  have : NeZero h := ⟨by omega⟩
  let site (j : ℕ) : OrderedRectSite n h := (x, Nat.cast j)
  let ed (j : ℕ) : OrderedRectBond n h := .inr (x,Nat.cast j)
  let entry := orderedRectFaceEntry hd hPos x
  have hSite (j : ℕ) (hj : j ≤ d-1) : site j ∈ orderedRectFaceFreshSites hd x := by
    apply Finset.mem_map.mpr
    refine ⟨⟨j,by omega⟩,Finset.mem_univ _,?_⟩
    refine Prod.ext (by rfl) ?_
    apply Fin.ext
    change j = (Nat.cast j : Fin (h+1)).val
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : j < h+1)]
  have hEdge (j : ℕ) (hj : j < d) : ed j ∈ orderedRectFaceFreshBonds hd x := by
    apply Finset.mem_map.mpr
    refine ⟨⟨j,hj⟩,Finset.mem_univ _,?_⟩
    apply congrArg Sum.inr
    refine Prod.ext (by rfl) ?_
    apply Fin.ext
    change j = (Nat.cast j : Fin h).val
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : j < h)]
  have hLink (j : ℕ) (hj : j < d-1) :
      orderedRectBondSrc (ed j) = site j ∧ orderedRectBondDst (ed j) = site (j+1) := by
    constructor <;> refine Prod.ext (by rfl) ?_ <;> apply Fin.ext
    · change (Nat.cast j : Fin h).val = (Nat.cast j : Fin (h+1)).val
      rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : j < h),
        Nat.mod_eq_of_lt (by omega : j < h+1)]
    · change (Nat.cast j : Fin h).val + 1 = (Nat.cast (j+1) : Fin (h+1)).val
      rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : j < h),
        Nat.mod_eq_of_lt (by omega : j+1 < h+1)]
  have hEntry : orderedRectBondSrc entry = site (d-1) ∧
      orderedRectBondDst entry = orderedRectFacePoint hd x := by
    constructor <;> refine Prod.ext (by rfl) ?_ <;> apply Fin.ext
    · change d-1 = (Nat.cast (d-1) : Fin (h+1)).val
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : d-1 < h+1)]
    · change d-1+1 = d
      omega
  have hStart : site 0 = orderedRectFaceBottom x := by simp [site,orderedRectFaceBottom]
  rw [← hStart]
  exact orderedMeshExposedCorridor_seam orderedRectBondSrc orderedRectBondDst w site ed
    (fun j hj => hSuccess.1 _ (hSite j hj)) (fun j hj => Or.inl (hLink j hj))
    (fun j hj => by
      obtain ⟨t,_,ht⟩ := hSuccess.2 _ (hEdge j (by omega))
      exact ⟨t,ht⟩)
    entry (orderedRectFacePoint hd x) (I entry) y (Or.inl hEntry) hContact
    (hSuccess.2 _ (orderedRectFaceEntry_mem hd hPos x))

end TFIMCKG
