module
public import TFIMCKG.OrderedRectExterior

/-! A free rectangular open lattice with one literal oriented index
per undirected nearest-neighbor bond, and arbitrary translated boxes. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

abbrev OrderedRectBond (n h : ℕ) := (Fin n × Fin (h+1)) ⊕ (Fin (n+1) × Fin h)

def orderedRectBondSrc {n h : ℕ} : OrderedRectBond n h → OrderedRectSite n h
  | .inl (x,y) => (x.castSucc,y)
  | .inr (x,y) => (x,y.castSucc)

def orderedRectBondDst {n h : ℕ} : OrderedRectBond n h → OrderedRectSite n h
  | .inl (x,y) => (x.succ,y)
  | .inr (x,y) => (x,y.succ)

def orderedRectForward {n h : ℕ} (x y : OrderedRectSite n h) : Prop :=
  (x.1 = y.1 ∧ x.2.val+1 = y.2.val) ∨ (x.2 = y.2 ∧ x.1.val+1 = y.1.val)

theorem orderedRectBond_forward {n h : ℕ} (e : OrderedRectBond n h) :
    orderedRectForward (orderedRectBondSrc e) (orderedRectBondDst e) := by
  rcases e with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

theorem orderedRectForward_has_bond {n h : ℕ} {a b : OrderedRectSite n h}
    (hab : orderedRectForward a b) :
    ∃ e : OrderedRectBond n h, orderedRectBondSrc e = a ∧ orderedRectBondDst e = b := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  rcases hab with ⟨hx,hy⟩|⟨hy,hx⟩
  · change x = u at hx
    subst u
    change y.val + 1 = v.val at hy
    have hy' : y.val < h := by have := v.isLt; omega
    exact ⟨.inr (x,⟨y.val,hy'⟩), Prod.ext rfl (Fin.ext rfl),
      Prod.ext rfl (Fin.ext hy)⟩
  · change y = v at hy
    subst v
    change x.val + 1 = u.val at hx
    have hx' : x.val < n := by have := u.isLt; omega
    exact ⟨.inl (⟨x.val,hx'⟩,y), Prod.ext (Fin.ext rfl) rfl,
      Prod.ext (Fin.ext hx) rfl⟩

theorem orderedRectForward_not_rev {n h : ℕ} {a b : OrderedRectSite n h}
    (hab : orderedRectForward a b) : ¬ orderedRectForward b a := by
  simp only [orderedRectForward, Fin.ext_iff] at *
  omega

theorem orderedRectBond_eq {n h : ℕ} {e f : OrderedRectBond n h}
    (hs : orderedRectBondSrc e = orderedRectBondSrc f)
    (hd : orderedRectBondDst e = orderedRectBondDst f) : e = f := by
  rcases e with ⟨x,y⟩|⟨x,y⟩ <;> rcases f with ⟨u,v⟩|⟨u,v⟩
  · exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg (fun z => z.1.val) hs))
      (congrArg (fun z : OrderedRectSite n h => z.2) hs))
  · have h1 := congrArg (fun z => z.1.val) hs
    have h2 := congrArg (fun z => z.1.val) hd
    change x.val = u.val at h1
    change x.val+1 = u.val at h2
    omega
  · have h1 := congrArg (fun z => z.2.val) hs
    have h2 := congrArg (fun z => z.2.val) hd
    change y.val = v.val at h1
    change y.val+1 = v.val at h2
    omega
  · exact congrArg Sum.inr (Prod.ext (congrArg (fun z : OrderedRectSite n h => z.1) hs)
      (Fin.ext (congrArg (fun z => z.2.val) hs)))

def orderedRectInside {n h : ℕ} (xl xr yl yr : ℕ) (z : OrderedRectSite n h) : Prop :=
  xl ≤ z.1.val ∧ z.1.val ≤ xr ∧ yl ≤ z.2.val ∧ z.2.val ≤ yr

theorem orderedRectExterior_iff_not_inside {n h xl xr yl yr : ℕ} (z : OrderedRectSite n h) :
    orderedRectExterior xl xr yl yr z ↔ ¬ orderedRectInside xl xr yl yr z := by
  unfold orderedRectExterior orderedRectInside
  omega

/-- An exterior spin can touch at most one spin inside an axis-aligned
box. This is the dangling-leaf property of the *actual* split graph. -/
theorem orderedRectInside_neighbor_unique {n h xl xr yl yr : ℕ}
    {a b c : OrderedRectSite n h}
    (ha : ¬ orderedRectInside xl xr yl yr a)
    (hb : orderedRectInside xl xr yl yr b) (hc : orderedRectInside xl xr yl yr c)
    (hab : orderedRectForward a b ∨ orderedRectForward b a)
    (hac : orderedRectForward a c ∨ orderedRectForward c a) : b = c := by
  unfold orderedRectInside orderedRectForward at *
  simp only [Fin.ext_iff] at *
  apply Prod.ext <;> apply Fin.ext <;> omega

/-- An explicit coordinate translation maps the complete abstract
radius-r square to its intended local box. No use of periodic wrapping. -/
def orderedOffsetSquare {n h : ℕ} (r xl yl : ℕ)
    (hx : xl+2*r ≤ n) (hy : yl+2*r ≤ h) :
    OrderedRectSite (2*r) (2*r) ↪ OrderedRectSite n h where
  toFun z :=
    (⟨xl+z.1.val,by have := z.1.isLt; omega⟩, ⟨yl+z.2.val,by have := z.2.isLt; omega⟩)
  inj' := by
    intro a b he
    have h1 := congrArg (fun z : OrderedRectSite n h => z.1.val) he
    have h2 := congrArg (fun z : OrderedRectSite n h => z.2.val) he
    apply Prod.ext <;> apply Fin.ext <;> dsimp at * <;> omega

theorem orderedOffsetSquare_range {n h r xl yl : ℕ}
    (hx : xl+2*r ≤ n) (hy : yl+2*r ≤ h) (z : OrderedRectSite n h) :
    (∃ q, orderedOffsetSquare r xl yl hx hy q = z) ↔
      orderedRectInside xl (xl+2*r) yl (yl+2*r) z := by
  constructor
  · rintro ⟨q,rfl⟩
    have h1 := q.1.isLt
    have h2 := q.2.isLt
    change xl ≤ xl+q.1.val ∧ xl+q.1.val ≤ xl+2*r ∧ yl ≤ yl+q.2.val ∧ yl+q.2.val ≤ yl+2*r
    omega
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨(⟨z.1.val-xl,by omega⟩,⟨z.2.val-yl,by omega⟩),?_⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp [orderedOffsetSquare] <;> omega

theorem orderedOffsetSquare_forward_iff {n h r xl yl : ℕ}
    (hx : xl+2*r ≤ n) (hy : yl+2*r ≤ h) (a b : OrderedRectSite (2*r) (2*r)) :
    orderedRectForward (orderedOffsetSquare r xl yl hx hy a) (orderedOffsetSquare r xl yl hx hy b) ↔
      orderedRectForward a b := by
  simp only [orderedRectForward, Fin.ext_iff]
  change (((xl+a.1.val = xl+b.1.val) ∧ (yl+a.2.val+1 = yl+b.2.val)) ∨
     ((yl+a.2.val = yl+b.2.val) ∧ (xl+a.1.val+1 = xl+b.1.val))) ↔ _
  omega

end TFIMCKG
