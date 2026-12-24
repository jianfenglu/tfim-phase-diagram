module
public import TFIMCKG.OrderedRectCanonicalSquare

/-! Orientation-preserving bond and vertex maps for an arbitrary translated
rectangular core, rather than only an odd-length square. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {n h nx ny xl yl : ℕ}

def orderedOffsetRect {n h : ℕ} (nx ny xl yl : ℕ)
    (hx : xl+nx ≤ n) (hy : yl+ny ≤ h) :
    OrderedRectSite nx ny ↪ OrderedRectSite n h where
  toFun z :=
    (⟨xl+z.1.val,by have := z.1.isLt; omega⟩, ⟨yl+z.2.val,by have := z.2.isLt; omega⟩)
  inj' := by
    intro a b he
    have h1 := congrArg (fun z : OrderedRectSite n h => z.1.val) he
    have h2 := congrArg (fun z : OrderedRectSite n h => z.2.val) he
    apply Prod.ext <;> apply Fin.ext <;> dsimp at * <;> omega

theorem orderedOffsetRect_range {n h nx ny xl yl : ℕ}
    (hx : xl+nx ≤ n) (hy : yl+ny ≤ h) (z : OrderedRectSite n h) :
    (∃ q, orderedOffsetRect nx ny xl yl hx hy q = z) ↔
      orderedRectInside xl (xl+nx) yl (yl+ny) z := by
  constructor
  · rintro ⟨q,rfl⟩
    have h1 := q.1.isLt
    have h2 := q.2.isLt
    change xl ≤ xl+q.1.val ∧ xl+q.1.val ≤ xl+nx ∧ yl ≤ yl+q.2.val ∧ yl+q.2.val ≤ yl+ny
    omega
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨(⟨z.1.val-xl,by omega⟩,⟨z.2.val-yl,by omega⟩),?_⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp [orderedOffsetRect] <;> omega

theorem orderedOffsetRect_forward_iff {n h nx ny xl yl : ℕ}
    (hx : xl+nx ≤ n) (hy : yl+ny ≤ h) (a b : OrderedRectSite nx ny) :
    orderedRectForward (orderedOffsetRect nx ny xl yl hx hy a) (orderedOffsetRect nx ny xl yl hx hy b) ↔
      orderedRectForward a b := by
  simp only [orderedRectForward, Fin.ext_iff]
  change (((xl+a.1.val = xl+b.1.val) ∧ (yl+a.2.val+1 = yl+b.2.val)) ∨
     ((yl+a.2.val = yl+b.2.val) ∧ (xl+a.1.val+1 = xl+b.1.val))) ↔ _
  omega

def orderedOffsetRectEquiv (hx : xl+nx ≤ n) (hy : yl+ny ≤ h) :
    OrderedRectSite nx ny ≃ OrderedRectCore (orderedRectInside (n := n) (h := h) xl (xl+nx) yl (yl+ny)) :=
  Equiv.ofBijective
    (fun z => ⟨orderedOffsetRect nx ny xl yl hx hy z,(orderedOffsetRect_range hx hy _).mp ⟨z,rfl⟩⟩)
    ⟨fun _ _ he => (orderedOffsetRect nx ny xl yl hx hy).injective (congrArg Subtype.val he),
      fun z => by
        obtain ⟨u,hu⟩ := (orderedOffsetRect_range hx hy z.1).mpr z.2
        exact ⟨u,Subtype.ext hu⟩⟩

theorem orderedOffsetRectInsideBond_exists (hx : xl+nx ≤ n) (hy : yl+ny ≤ h)
    (a : OrderedRectBond nx ny) :
    ∃ e : OrderedRectInsideBond (orderedRectInside (n := n) (h := h) xl (xl+nx) yl (yl+ny)),
      orderedRectInnerSrc e = orderedOffsetRectEquiv hx hy (orderedRectBondSrc a) ∧
      orderedRectInnerDst e = orderedOffsetRectEquiv hx hy (orderedRectBondDst a) := by
  let s := orderedOffsetRectEquiv hx hy (orderedRectBondSrc a)
  let d := orderedOffsetRectEquiv hx hy (orderedRectBondDst a)
  have hf : orderedRectForward s.1 d.1 :=
    (orderedOffsetRect_forward_iff hx hy _ _).mpr (orderedRectBond_forward a)
  obtain ⟨e,h1,h2⟩ := orderedRectForward_has_bond hf
  have hs := h1 ▸ s.2
  have hd := h2 ▸ d.2
  exact ⟨⟨⟨e,iff_of_true hs hd⟩,hs⟩,Subtype.ext h1,Subtype.ext h2⟩

def orderedOffsetRectInsideBondEquiv (hx : xl+nx ≤ n) (hy : yl+ny ≤ h) :
    OrderedRectBond nx ny ≃
      OrderedRectInsideBond (orderedRectInside (n := n) (h := h) xl (xl+nx) yl (yl+ny)) := by
  let f := fun a => (orderedOffsetRectInsideBond_exists hx hy a).choose
  let ev := orderedOffsetRectEquiv hx hy
  have hf (e) := (orderedOffsetRectInsideBond_exists hx hy e).choose_spec
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    have h1 := congrArg orderedRectInnerSrc he
    have h2 := congrArg orderedRectInnerDst he
    exact orderedRectBond_eq (ev.injective ((hf a).1.symm.trans (h1.trans (hf b).1)))
      (ev.injective ((hf a).2.symm.trans (h2.trans (hf b).2)))
  · intro q
    obtain ⟨a,ha⟩ := ev.surjective (orderedRectInnerSrc q)
    obtain ⟨b,hb⟩ := ev.surjective (orderedRectInnerDst q)
    have hrel : orderedRectForward (ev a).val (ev b).val := by
      rw [ha,hb]
      exact orderedRectBond_forward q.1.1
    have hrel' : orderedRectForward a b := (orderedOffsetRect_forward_iff hx hy _ _).mp hrel
    obtain ⟨e,he,he'⟩ := orderedRectForward_has_bond hrel'
    refine ⟨e,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    have hs := (hf e).1.trans ((congrArg ev he).trans ha)
    have hd := (hf e).2.trans ((congrArg ev he').trans hb)
    exact orderedRectBond_eq (congrArg Subtype.val hs) (congrArg Subtype.val hd)

theorem orderedOffsetRectInsideBond_eq (hx : xl+nx ≤ n) (hy : yl+ny ≤ h)
    (a : OrderedRectBond nx ny) :
    orderedRectInnerSrc (orderedOffsetRectInsideBondEquiv hx hy a) =
        orderedOffsetRectEquiv hx hy (orderedRectBondSrc a) ∧
    orderedRectInnerDst (orderedOffsetRectInsideBondEquiv hx hy a) =
        orderedOffsetRectEquiv hx hy (orderedRectBondDst a) :=
  (orderedOffsetRectInsideBond_exists hx hy a).choose_spec


end TFIMCKG
