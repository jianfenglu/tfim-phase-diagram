module
public import TFIMCKG.OrderedGhostRowBudget

/-! Spatial geometry needed by the maximal exterior wiring: the
complement of a strictly interior rectangle is connected by nearest
neighbor bonds in one finite unchanged chart. -/
@[expose] public noncomputable section
namespace TFIMCKG

abbrev OrderedRectSite (n h : ℕ) := Fin (n+1) × Fin (h+1)

def orderedRectExterior {n h : ℕ} (xl xr yl yr : ℕ) (z : OrderedRectSite n h) : Prop :=
    z.1.val < xl ∨ xr < z.1.val ∨ z.2.val < yl ∨ yr < z.2.val

def orderedRectExteriorStep {n h : ℕ} (P : OrderedRectSite n h → Prop)
    (x y : OrderedRectSite n h) : Prop :=
  P x ∧ P y ∧ ((x.1 = y.1 ∧ x.2.val+1 = y.2.val) ∨
              (x.2 = y.2 ∧ x.1.val+1 = y.1.val))

def orderedRectExteriorPath {n h : ℕ} (P : OrderedRectSite n h → Prop)
    (x y : OrderedRectSite n h) : Prop :=
  Relation.EqvGen (orderedRectExteriorStep P) x y

private theorem orderedExteriorVertical_to_zero {n h : ℕ} (P : OrderedRectSite n h → Prop)
    (x : Fin (n+1)) (y : Fin (h+1))
    (H : ∀ j : Fin (h+1), j.val ≤ y.val → P (x,j)) :
    orderedRectExteriorPath P (x,0) (x,y) := by
  have aux (k : ℕ) (hk : k ≤ y.val) :
      orderedRectExteriorPath P (x,0) (x,⟨k,hk.trans_lt y.isLt⟩) := by
    unfold orderedRectExteriorPath
    induction k with
    | zero => exact Relation.EqvGen.refl _
    | succ k ih =>
      have hh : k ≤ y.val := by omega
      refine Relation.EqvGen.trans _ (x,⟨k,hh.trans_lt y.isLt⟩) _ (ih hh) ?_
      exact Relation.EqvGen.rel _ _ ⟨H _ hh,H _ hk,Or.inl ⟨rfl,rfl⟩⟩
  have he : (⟨y.val,y.val.le_refl.trans_lt y.isLt⟩ : Fin (h+1)) = y := Fin.ext rfl
  simpa only [he] using aux y.val le_rfl

private theorem orderedExteriorHorizontal_to_zero {n h : ℕ} (P : OrderedRectSite n h → Prop)
    (x : Fin (n+1)) (y : Fin (h+1))
    (H : ∀ i : Fin (n+1), i.val ≤ x.val → P (i,y)) :
    orderedRectExteriorPath P (0,y) (x,y) := by
  have aux (k : ℕ) (hk : k ≤ x.val) :
      orderedRectExteriorPath P (0,y) (⟨k,hk.trans_lt x.isLt⟩,y) := by
    unfold orderedRectExteriorPath
    induction k with
    | zero => exact Relation.EqvGen.refl _
    | succ k ih =>
      have hh : k ≤ x.val := by omega
      refine Relation.EqvGen.trans _ (⟨k,hh.trans_lt x.isLt⟩,y) _ (ih hh) ?_
      exact Relation.EqvGen.rel _ _ ⟨H _ hh,H _ hk,Or.inr ⟨rfl,rfl⟩⟩
  have he : (⟨x.val,x.val.le_refl.trans_lt x.isLt⟩ : Fin (n+1)) = x := Fin.ext rfl
  simpa only [he] using aux x.val le_rfl

/-- A horizontal-first or vertical-first path goes to the same corner
without entering the interior rectangle. No boundary identification
is used to prove this spatial connectivity. -/
theorem orderedRectExterior_enters_corner {n h xl xr yl yr : ℕ}
    (hxl : 0 < xl) (hyl : 0 < yl) (z : OrderedRectSite n h)
    (hz : orderedRectExterior xl xr yl yr z) :
    orderedRectExteriorPath (orderedRectExterior xl xr yl yr) (0,0) z := by
  rcases z with ⟨x,y⟩
  let P := orderedRectExterior (n := n) (h := h) xl xr yl yr
  by_cases hx : x.val < xl ∨ xr < x.val
  · have hz₁ : orderedRectExteriorPath P (0,0) (x,0) :=
      orderedExteriorHorizontal_to_zero P x 0 (fun _ _ => Or.inr (Or.inr (Or.inl hyl)))
    have hz₂ : orderedRectExteriorPath P (x,0) (x,y) :=
      orderedExteriorVertical_to_zero P x y (fun _ _ => hx.elim Or.inl (fun h => Or.inr (Or.inl h)))
    exact Relation.EqvGen.trans _ _ _ hz₁ hz₂
  · have hy : y.val < yl ∨ yr < y.val := by
      rcases hz with hz|hz|hz|hz
      · exact False.elim (hx (.inl hz))
      · exact False.elim (hx (.inr hz))
      · exact .inl hz
      · exact .inr hz
    have hz₁ : orderedRectExteriorPath P (0,0) (0,y) :=
      orderedExteriorVertical_to_zero P 0 y (fun _ _ => Or.inl hxl)
    have hz₂ : orderedRectExteriorPath P (0,y) (x,y) :=
      orderedExteriorHorizontal_to_zero P x y (fun _ _ => Or.inr (Or.inr hy))
    exact Relation.EqvGen.trans _ _ _ hz₁ hz₂

theorem orderedRectExterior_connected {n h xl xr yl yr : ℕ}
    (hxl : 0 < xl) (hyl : 0 < yl) {x y : OrderedRectSite n h}
    (hx : orderedRectExterior xl xr yl yr x) (hy : orderedRectExterior xl xr yl yr y) :
    orderedRectExteriorPath (orderedRectExterior xl xr yl yr) x y :=
  Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (orderedRectExterior_enters_corner hxl hyl x hx))
    (orderedRectExterior_enters_corner hxl hyl y hy)

/-- On the actual maximal exterior support, any spatial site outside
the rectangle joins the permanent ghost, at every time. The two inputs
are actual positively coupled nearest-neighbor and ghost edge indices,
not a wired cluster or comparison premise. -/
theorem orderedRectExterior_all_wired_to_ghost {n h xl xr yl yr : ℕ}
    {I E V Time : Type*} (hxl : 0 < xl) (hyl : 0 < yl)
    (src dst : E → V) (K : I ⊕ E → ℝ)
    (p : OrderedRectSite n h → Time → V) (ghost : V)
    (s : OrderedRectSite n h) (hs : orderedRectExterior xl xr yl yr s)
    (hNbr : ∀ x y, orderedRectExteriorStep (orderedRectExterior xl xr yl yr) x y →
      ∀ t, ∃ e, 0 < K (.inr e) ∧ src e = p x t ∧ dst e = p y t)
    (hGhost : ∀ t, ∃ e, 0 < K (.inr e) ∧ src e = p s t ∧ dst e = ghost)
    (x : OrderedRectSite n h) (hx : orderedRectExterior xl xr yl yr x)
    (t : Time) :
    fkIntrinsicConnected src dst (fkMaxExterior K) (p x t) ghost := by
  classical
  have hConn := orderedRectExterior_connected hxl hyl hx hs
  have hc : fkIntrinsicConnected src dst (fkMaxExterior K) (p x t) (p s t) := by
    clear hx hs hGhost
    induction hConn with
    | refl x => exact Relation.EqvGen.refl _
    | rel x y h =>
      obtain ⟨e,he,hs',hd'⟩ := hNbr x y h t
      exact Relation.EqvGen.rel _ _ ⟨e,by simp [fkMaxExterior,he],hs',hd'⟩
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  obtain ⟨e,he,hs',hd'⟩ := hGhost t
  exact Relation.EqvGen.trans _ _ _ hc (Relation.EqvGen.rel _ _ ⟨e,by simp [fkMaxExterior,he],hs',hd'⟩)

end TFIMCKG
