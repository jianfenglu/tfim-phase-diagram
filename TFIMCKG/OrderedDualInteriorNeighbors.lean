module
public import TFIMCKG.OrderedDualBoundaryDegree

/-! The four literal candidates adjacent to a bounded dual face.
A missing horizontal neighbor is represented by the original cell
and is never selected: the corresponding primal side is monochromatic. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

def orderedDualSouth {W H : ℕ} (x : Fin W) (y : Fin H) : OrderedDualRectVertex W H :=
  if hy : 0<y.val then .inr (x,⟨y.val-1,by have := y.isLt; omega⟩) else .inl false

def orderedDualEast {W H : ℕ} (x : Fin W) (y : Fin H) : OrderedDualRectVertex W H :=
  if hx : x.val+1<W then .inr (⟨x.val+1,hx⟩,y) else .inr (x,y)

def orderedDualNorth {W H : ℕ} (x : Fin W) (y : Fin H) : OrderedDualRectVertex W H :=
  if hy : y.val+1<H then .inr (x,⟨y.val+1,hy⟩) else .inl true

def orderedDualWest {W H : ℕ} (x : Fin W) (y : Fin H) : OrderedDualRectVertex W H :=
  if hx : 0<x.val then .inr (⟨x.val-1,by have := x.isLt; omega⟩,y) else .inr (x,y)

theorem orderedDualSouth_valid {W H : ℕ} (f : ℕ→ℕ→Bool) (x : Fin W) (y : Fin H)
    (h : f x.val y.val≠f (x.val+1) y.val) :
    (orderedDualRectGraph W H f).Adj (.inr (x,y)) (orderedDualSouth x y) := by
  unfold orderedDualSouth
  split
  · apply Or.inr
    exact Or.inr ⟨rfl,by dsimp; omega,h⟩
  · apply Or.inr
    have hy : y.val=0 := by omega
    exact ⟨hy,by simpa only [hy] using h⟩

theorem orderedDualEast_valid {W H : ℕ} (f : ℕ→ℕ→Bool) (x : Fin W) (y : Fin H)
    (hRight : ∀ j≤H, f W j=false)
    (h : f (x.val+1) y.val≠f (x.val+1) (y.val+1)) :
    (orderedDualRectGraph W H f).Adj (.inr (x,y)) (orderedDualEast x y) := by
  unfold orderedDualEast
  split
  · exact Or.inl (Or.inl ⟨rfl,rfl,h⟩)
  · have hx : x.val+1=W := by have := x.isLt; omega
    exact (h (by rw [hx,hRight _ y.isLt.le,hRight _ y.isLt])).elim

theorem orderedDualNorth_valid {W H : ℕ} (f : ℕ→ℕ→Bool) (x : Fin W) (y : Fin H)
    (h : f x.val (y.val+1)≠f (x.val+1) (y.val+1)) :
    (orderedDualRectGraph W H f).Adj (.inr (x,y)) (orderedDualNorth x y) := by
  unfold orderedDualNorth
  split
  · exact Or.inl (Or.inr ⟨rfl,rfl,h⟩)
  · have hy : y.val+1=H := by have := y.isLt; omega
    exact Or.inl ⟨hy,by simpa only [hy] using h⟩

theorem orderedDualWest_valid {W H : ℕ} (f : ℕ→ℕ→Bool) (x : Fin W) (y : Fin H)
    (hLeft : ∀ j≤H, f 0 j=true)
    (h : f x.val y.val≠f x.val (y.val+1)) :
    (orderedDualRectGraph W H f).Adj (.inr (x,y)) (orderedDualWest x y) := by
  unfold orderedDualWest
  split
  · exact Or.inr (Or.inl ⟨by dsimp; omega,rfl,h⟩)
  · have hx : x.val=0 := by omega
    exact (h (by rw [hx,hLeft _ y.isLt.le,hLeft _ y.isLt])).elim

theorem orderedDualInterior_adj_cases {W H : ℕ} (f : ℕ→ℕ→Bool)
    (x : Fin W) (y : Fin H) (z : OrderedDualRectVertex W H)
    (h : (orderedDualRectGraph W H f).Adj (.inr (x,y)) z) :
    (z=orderedDualSouth x y ∧ f x.val y.val≠f (x.val+1) y.val) ∨
    (z=orderedDualEast x y ∧ f (x.val+1) y.val≠f (x.val+1) (y.val+1)) ∨
    (z=orderedDualNorth x y ∧ f x.val (y.val+1)≠f (x.val+1) (y.val+1)) ∨
    (z=orderedDualWest x y ∧ f x.val y.val≠f x.val (y.val+1)) := by
  rcases z with (b|⟨u,v⟩)
  · cases b
    · change False ∨ (y.val=0 ∧ _) at h
      obtain ⟨hy,hF⟩ := h.resolve_left id
      exact Or.inl ⟨by simp [orderedDualSouth,hy],by simpa only [hy] using hF⟩
    · change (y.val+1=H ∧ _) ∨ False at h
      obtain ⟨hy,hF⟩ := h.resolve_right id
      exact Or.inr (Or.inr (Or.inl
        ⟨by simp [orderedDualNorth,hy],by simpa only [hy] using hF⟩))
  · rcases h with (⟨hu,hv,hF⟩|⟨hu,hv,hF⟩)|(⟨hu,hv,hF⟩|⟨hu,hv,hF⟩)
    · have hx : x.val+1<W := hu ▸ u.isLt
      refine Or.inr (Or.inl ⟨?_,by simpa only [hu] using hF⟩)
      rw [orderedDualEast,dif_pos hx]
      congr 1
      exact Prod.ext (Fin.ext hu) (Fin.ext hv)
    · have hy : y.val+1<H := hv ▸ v.isLt
      refine Or.inr (Or.inr (Or.inl ⟨?_,by simpa only [hv] using hF⟩))
      rw [orderedDualNorth,dif_pos hy]
      congr 1
      exact Prod.ext (Fin.ext hu) (Fin.ext hv)
    · have hx : 0<x.val := by omega
      refine Or.inr (Or.inr (Or.inr ⟨?_,by simpa only [hv] using hF⟩))
      rw [orderedDualWest,dif_pos hx]
      congr 1
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext hv.symm)
    · have hy : 0<y.val := by omega
      refine Or.inl ⟨?_,by simpa only [hu] using hF⟩
      rw [orderedDualSouth,dif_pos hy]
      congr 1
      exact Prod.ext (Fin.ext hu.symm) (Fin.ext (by dsimp; omega))

end TFIMCKG
