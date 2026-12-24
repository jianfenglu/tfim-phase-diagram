module
public import TFIMCKG.OrderedFKExposedMeshProfile
public import TFIMCKG.OrderedFKExposedFaceTrial
public import TFIMCKG.OrderedRectSpatial

/-! The fresh vertical corridors in the literal open rectangle.
The coordinates are physical lattice coordinates, not labels of
connected components. Distinct horizontal locations have disjoint
fresh supports including both temporal and spatial cells. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedRectFaceUpper (n h d : ℕ) : Finset (OrderedRectSite n h) :=
  Finset.univ.filter fun z => d ≤ z.2.val

def orderedRectFaceOldMask (n h d : ℕ) (e : OrderedRectBond n h) : Bool :=
  decide (orderedRectBondSrc e ∈ orderedRectFaceUpper n h d ∧
    orderedRectBondDst e ∈ orderedRectFaceUpper n h d)

theorem orderedRectFaceOldMask_mem (n h d : ℕ) (e : OrderedRectBond n h)
    (he : orderedRectFaceOldMask n h d e = true) :
    orderedRectBondSrc e ∈ orderedRectFaceUpper n h d ∧
      orderedRectBondDst e ∈ orderedRectFaceUpper n h d := of_decide_eq_true he

def orderedRectFacePoint {n h d : ℕ} (hd : d ≤ h) (x : Fin (n+1)) :
    OrderedRectSite n h := (x,⟨d,by omega⟩)

def orderedRectFaceBottom {n h : ℕ} (x : Fin (n+1)) : OrderedRectSite n h := (x,0)

def orderedRectFaceFreshSites {n h d : ℕ} (hd : d ≤ h) (x : Fin (n+1)) :
    Finset (OrderedRectSite n h) :=
  (Finset.univ : Finset (Fin d)).map ⟨fun y => (x,⟨y.val,by have := y.isLt; omega⟩),
    fun _ _ e => Fin.ext <| congrArg (fun p : OrderedRectSite n h => p.2.val) e⟩

def orderedRectFaceFreshBonds {n h d : ℕ} (hd : d ≤ h) (x : Fin (n+1)) :
    Finset (OrderedRectBond n h) :=
  (Finset.univ : Finset (Fin d)).map ⟨fun y => .inr (x,⟨y.val, y.isLt.trans_le hd⟩),
    fun _ _ e => Fin.ext <| congrArg (fun p : Fin (n+1) × Fin h => p.2.val) (Sum.inr.inj e)⟩

def orderedRectFaceEntry {n h d : ℕ} (hd : d ≤ h) (hPos : 0 < d) (x : Fin (n+1)) :
    OrderedRectBond n h := .inr (x,⟨d-1,by omega⟩)

theorem orderedRectFaceEntry_mem {n h d : ℕ} (hd : d ≤ h) (hPos : 0 < d)
    (x : Fin (n+1)) : orderedRectFaceEntry hd hPos x ∈ orderedRectFaceFreshBonds hd x :=
  Finset.mem_map.mpr ⟨⟨d-1,by omega⟩,Finset.mem_univ _,rfl⟩

theorem orderedRectFaceFreshSites_char {n h d : ℕ} (hd : d ≤ h) (x : Fin (n+1))
    {z : OrderedRectSite n h} (hz : z ∈ orderedRectFaceFreshSites hd x) :
    z.1 = x ∧ z.2.val < d := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hz
  exact ⟨rfl,j.isLt⟩

theorem orderedRectFaceFreshBonds_char {n h d : ℕ} (hd : d ≤ h) (x : Fin (n+1))
    {e : OrderedRectBond n h} (he : e ∈ orderedRectFaceFreshBonds hd x) :
    ∃ j : Fin h, e = .inr (x,j) ∧ j.val < d := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp he
  exact ⟨_,rfl,j.isLt⟩

theorem orderedRectFaceFreshSites_card {n h d : ℕ} (hd : d ≤ h) (x : Fin (n+1)) :
    (orderedRectFaceFreshSites hd x).card = d := by simp [orderedRectFaceFreshSites]

theorem orderedRectFaceFreshBonds_card {n h d : ℕ} (hd : d ≤ h) (x : Fin (n+1)) :
    (orderedRectFaceFreshBonds hd x).card = d := by simp [orderedRectFaceFreshBonds]

private theorem orderedRectSupport_cases {V E : Type*} {M : ℕ}
    (S : Finset V) (F : Finset E) (I : E → Finset (Fin (M+1))) {a : GraphFKEdge V E M}
    (ha : a ∈ orderedMeshCorridorSupport M S F I) :
    ∃ z ∈ S.disjSum F, a ∈ match z with
      | .inl v => orderedMeshTimeCells M E v
      | .inr e => orderedMeshBridgeCells M V e (I e) := Finset.mem_biUnion.mp ha

theorem orderedRectFaceCorridor_fresh {M n h d : ℕ} (hd : d ≤ h) (x : Fin (n+1))
    (I : OrderedRectBond n h → Finset (Fin (M+1))) :
    Disjoint (orderedMeshCorridorSupport M (orderedRectFaceFreshSites hd x) (orderedRectFaceFreshBonds hd x) I)
      (orderedMeshExposedCells M (orderedRectFaceOldMask n h d) (orderedRectFaceUpper n h d)) := by
  apply Finset.disjoint_left.mpr
  intro e he hExp
  obtain ⟨z,hz,hS⟩ := orderedRectSupport_cases _ _ _ he
  rcases z with y|f
  · have hy : y ∈ orderedRectFaceFreshSites hd x := by simpa using hz
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hS
    have hv := (Finset.mem_filter.mp hExp).2
    change y ∈ orderedRectFaceUpper n h d at hv
    have hyt := (orderedRectFaceFreshSites_char hd x hy).2
    have hh : d ≤ y.2.val := (Finset.mem_filter.mp hv).2
    omega
  · have hf : f ∈ orderedRectFaceFreshBonds hd x := by simpa using hz
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hS
    have hv := (Finset.mem_filter.mp hExp).2
    change orderedRectFaceOldMask n h d f = true at hv
    obtain ⟨j,rfl,hj⟩ := orderedRectFaceFreshBonds_char hd x hf
    have hLo := (orderedRectFaceOldMask_mem n h d _ hv).1
    have hh : d ≤ j.val := (Finset.mem_filter.mp hLo).2
    omega

theorem orderedRectFaceCorridor_disjoint {M n h d : ℕ} (hd : d ≤ h)
    {x y : Fin (n+1)} (hxy : x ≠ y)
    (I J : OrderedRectBond n h → Finset (Fin (M+1))) :
    Disjoint (orderedMeshCorridorSupport M (orderedRectFaceFreshSites hd x) (orderedRectFaceFreshBonds hd x) I)
      (orderedMeshCorridorSupport M (orderedRectFaceFreshSites hd y) (orderedRectFaceFreshBonds hd y) J) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,hi,hAi⟩ := orderedRectSupport_cases _ _ _ ha
  obtain ⟨j,hj,hAj⟩ := orderedRectSupport_cases _ _ _ hb
  rcases i with s|e <;> rcases j with t|f
  · have hs := orderedRectFaceFreshSites_char hd x (by simpa using hi : s ∈ orderedRectFaceFreshSites hd x)
    have ht := orderedRectFaceFreshSites_char hd y (by simpa using hj : t ∈ orderedRectFaceFreshSites hd y)
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hAi
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hAj
    have h := congrArg (fun z : OrderedRectSite n h × Fin (M+1) => z.1.1)
      (Sum.inr.inj (hu.trans hv.symm))
    exact hxy (hs.1.symm.trans (h.trans ht.1))
  · obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hAi
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hAj
    exact Sum.inr_ne_inl (hu.trans hv.symm)
  · obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hAi
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hAj
    exact Sum.inl_ne_inr (hu.trans hv.symm)
  · obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hAi
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hAj
    obtain ⟨p,rfl,_⟩ := orderedRectFaceFreshBonds_char hd x
      (by simpa using hi : e ∈ orderedRectFaceFreshBonds hd x)
    obtain ⟨q,rfl,_⟩ := orderedRectFaceFreshBonds_char hd y
      (by simpa using hj : f ∈ orderedRectFaceFreshBonds hd y)
    exact hxy (congrArg Prod.fst (Sum.inr.inj (congrArg Prod.fst (Sum.inl.inj (hu.trans hv.symm)))))

end TFIMCKG
