module
public import TFIMCKG.OrderedRectLocalChart
public import TFIMCKG.CriticalFaceBudget

/-! Exact translation of the inside spatial bonds and all four
boundary faces of any interior rectangular comparison square. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
set_option maxHeartbeats 1200000

variable {n h r xl yl : ℕ}

def orderedOffsetSquareEquiv (hx : xl+2*r ≤ n) (hy : yl+2*r ≤ h) :
    OrderedRectSite (2*r) (2*r) ≃ OrderedRectCore (orderedRectInside (n := n) (h := h) xl (xl+2*r) yl (yl+2*r)) :=
  Equiv.ofBijective
    (fun z => ⟨orderedOffsetSquare r xl yl hx hy z,(orderedOffsetSquare_range hx hy _).mp ⟨z,rfl⟩⟩)
    ⟨fun _ _ he => (orderedOffsetSquare r xl yl hx hy).injective (congrArg Subtype.val he),
      fun z => by
        obtain ⟨u,hu⟩ := (orderedOffsetSquare_range hx hy z.1).mpr z.2
        exact ⟨u,Subtype.ext hu⟩⟩

theorem orderedOffsetInsideBond_exists (hx : xl+2*r ≤ n) (hy : yl+2*r ≤ h)
    (a : OrderedRectBond (2*r) (2*r)) :
    ∃ e : OrderedRectInsideBond (orderedRectInside (n := n) (h := h) xl (xl+2*r) yl (yl+2*r)),
      orderedRectInnerSrc e = orderedOffsetSquareEquiv hx hy (orderedRectBondSrc a) ∧
      orderedRectInnerDst e = orderedOffsetSquareEquiv hx hy (orderedRectBondDst a) := by
  let s := orderedOffsetSquareEquiv hx hy (orderedRectBondSrc a)
  let d := orderedOffsetSquareEquiv hx hy (orderedRectBondDst a)
  have hf : orderedRectForward s.1 d.1 :=
    (orderedOffsetSquare_forward_iff hx hy _ _).mpr (orderedRectBond_forward a)
  obtain ⟨e,h1,h2⟩ := orderedRectForward_has_bond hf
  have hs := h1 ▸ s.2
  have hd := h2 ▸ d.2
  exact ⟨⟨⟨e,iff_of_true hs hd⟩,hs⟩,Subtype.ext h1,Subtype.ext h2⟩

def orderedOffsetInsideBondEquiv (hx : xl+2*r ≤ n) (hy : yl+2*r ≤ h) :
    OrderedRectBond (2*r) (2*r) ≃
      OrderedRectInsideBond (orderedRectInside (n := n) (h := h) xl (xl+2*r) yl (yl+2*r)) := by
  let f := fun a => (orderedOffsetInsideBond_exists hx hy a).choose
  let ev := orderedOffsetSquareEquiv hx hy
  have hf (e) := (orderedOffsetInsideBond_exists hx hy e).choose_spec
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
    have hrel' : orderedRectForward a b := (orderedOffsetSquare_forward_iff hx hy _ _).mp hrel
    obtain ⟨e,he,he'⟩ := orderedRectForward_has_bond hrel'
    refine ⟨e,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    have hs := (hf e).1.trans ((congrArg ev he).trans ha)
    have hd := (hf e).2.trans ((congrArg ev he').trans hb)
    exact orderedRectBond_eq (congrArg Subtype.val hs) (congrArg Subtype.val hd)

theorem orderedOffsetInsideBond_eq (hx : xl+2*r ≤ n) (hy : yl+2*r ≤ h)
    (a : OrderedRectBond (2*r) (2*r)) :
    orderedRectInnerSrc (orderedOffsetInsideBondEquiv hx hy a) =
        orderedOffsetSquareEquiv hx hy (orderedRectBondSrc a) ∧
    orderedRectInnerDst (orderedOffsetInsideBondEquiv hx hy a) =
        orderedOffsetSquareEquiv hx hy (orderedRectBondDst a) :=
  (orderedOffsetInsideBond_exists hx hy a).choose_spec

def orderedOffsetExitOuter (hxl : 0 < xl) (hyl : 0 < yl)
    (hxr : xl+2*r < n) (hyr : yl+2*r < h) (e : CriticalSquareExit r) : OrderedRectSite n h :=
  let x : Fin (n+1) := ⟨xl+e.2.val,by have := e.2.isLt; omega⟩
  let y : Fin (h+1) := ⟨yl+e.2.val,by have := e.2.isLt; omega⟩
  let xL : Fin (n+1) := ⟨xl-1,by omega⟩
  let xR : Fin (n+1) := ⟨xl+2*r+1,by omega⟩
  let yL : Fin (h+1) := ⟨yl-1,by omega⟩
  let yR : Fin (h+1) := ⟨yl+2*r+1,by omega⟩
  if e.1.val = 0 then (xL,y)
  else if e.1.val = 1 then (xR,y)
  else if e.1.val = 2 then (x,yL)
  else (x,yR)

theorem orderedOffsetExitOuter_not_inside (hxl : 0 < xl) (hyl : 0 < yl)
    (hxr : xl+2*r < n) (hyr : yl+2*r < h) (e : CriticalSquareExit r) :
    ¬ orderedRectInside xl (xl+2*r) yl (yl+2*r) (orderedOffsetExitOuter hxl hyl hxr hyr e) := by
  unfold orderedOffsetExitOuter
  split_ifs <;> simp only [orderedRectInside] <;> omega

theorem orderedOffsetExitOuter_injective (hxl : 0 < xl) (hyl : 0 < yl)
    (hxr : xl+2*r < n) (hyr : yl+2*r < h) :
    Function.Injective (orderedOffsetExitOuter hxl hyl hxr hyr) := by
  intro e f hef
  have h₁ := congrArg (fun z : OrderedRectSite n h => z.1.val) hef
  have h₂ := congrArg (fun z : OrderedRectSite n h => z.2.val) hef
  have he := e.2.isLt
  have hf := f.2.isLt
  have hei := e.1.isLt
  have hfi := f.1.isLt
  apply Prod.ext <;> apply Fin.ext <;>
    unfold orderedOffsetExitOuter at h₁ h₂ <;>
    split_ifs at h₁ h₂ <;> dsimp at h₁ h₂ <;> omega

theorem orderedOffsetExit_forward_or_reverse (hxl : 0 < xl) (hyl : 0 < yl)
    (hxr : xl+2*r < n) (hyr : yl+2*r < h) (e : CriticalSquareExit r) :
    let a := orderedOffsetSquare r xl yl hxr.le hyr.le (criticalExitInner r e)
    let b := orderedOffsetExitOuter hxl hyl hxr hyr e
    orderedRectForward a b ∨ orderedRectForward b a := by
  dsimp only [orderedOffsetExitOuter,criticalExitInner,orderedRectForward]
  split_ifs <;>
    simp [orderedOffsetSquare, Fin.ext_iff] <;> omega

theorem orderedOffsetFaces_complete (hxl : 0 < xl) (hyl : 0 < yl)
    (hxr : xl+2*r < n) (hyr : yl+2*r < h)
    (x : OrderedRectSite (2*r) (2*r)) (y : OrderedRectSite n h)
    (hy : ¬ orderedRectInside xl (xl+2*r) yl (yl+2*r) y)
    (ha : orderedRectForward (orderedOffsetSquare r xl yl hxr.le hyr.le x) y ∨
          orderedRectForward y (orderedOffsetSquare r xl yl hxr.le hyr.le x)) :
    ∃ e : CriticalSquareExit r, criticalExitInner r e = x ∧ orderedOffsetExitOuter hxl hyl hxr hyr e = y := by
  have h₁ := x.1.isLt
  have h₂ := x.2.isLt
  unfold orderedRectInside at hy
  simp only [orderedRectForward,Fin.ext_iff,orderedOffsetSquare,Function.Embedding.coeFn_mk] at ha
  rcases ha with (⟨h1,h2⟩|⟨h1,h2⟩)|(⟨h1,h2⟩|⟨h1,h2⟩)
  · have hv : x.2.val = 2*r := by omega
    refine ⟨(3,x.1), ?_,?_⟩
    · apply Prod.ext <;> apply Fin.ext <;> simp [criticalExitInner,hv]
    · apply Prod.ext <;> apply Fin.ext <;> simp [orderedOffsetExitOuter] <;> omega
  · have hv : x.1.val = 2*r := by omega
    refine ⟨(1,x.2), ?_,?_⟩
    · apply Prod.ext <;> apply Fin.ext <;> simp [criticalExitInner,hv]
    · apply Prod.ext <;> apply Fin.ext <;> simp [orderedOffsetExitOuter] <;> omega
  · have hv : x.2.val = 0 := by omega
    refine ⟨(2,x.1), ?_,?_⟩
    · apply Prod.ext <;> apply Fin.ext <;> simp [criticalExitInner,hv]
    · apply Prod.ext <;> apply Fin.ext <;> simp [orderedOffsetExitOuter] <;> omega
  · have hv : x.1.val = 0 := by omega
    refine ⟨(0,x.2), ?_,?_⟩
    · apply Prod.ext <;> apply Fin.ext <;> simp [criticalExitInner,hv]
    · apply Prod.ext <;> apply Fin.ext <;> simp [orderedOffsetExitOuter] <;> omega


theorem orderedRectMixed_exists {P : OrderedRectSite n h → Prop}
    (a : OrderedRectCore P) (b : OrderedRectOuter P)
    (h : orderedRectForward a.val b.val ∨ orderedRectForward b.val a.val) :
    ∃ e : OrderedRectMixedBond P,
      (orderedRectMixedEndpoints e).1 = a ∧ (orderedRectMixedEndpoints e).2 = b := by
  rcases h with hab|hba
  · obtain ⟨e,h1,h2⟩ := orderedRectForward_has_bond hab
    have hp : P (orderedRectBondSrc e) := h1 ▸ a.2
    have hn : ¬ P (orderedRectBondDst e) := h2 ▸ b.2
    let q : OrderedRectMixedBond P := ⟨e,fun h => hn (h.mp hp)⟩
    refine ⟨q,?_⟩
    unfold orderedRectMixedEndpoints
    rw [dite_eq_left (show P (orderedRectBondSrc q.1) from hp)]
    exact ⟨Subtype.ext h1,Subtype.ext h2⟩
  · obtain ⟨e,h1,h2⟩ := orderedRectForward_has_bond hba
    have hn : ¬ P (orderedRectBondSrc e) := h1 ▸ b.2
    have hp : P (orderedRectBondDst e) := h2 ▸ a.2
    let q : OrderedRectMixedBond P := ⟨e,fun h => hn (h.mpr hp)⟩
    refine ⟨q,?_⟩
    unfold orderedRectMixedEndpoints
    rw [dite_eq_right (show ¬ P (orderedRectBondSrc q.1) from hn)]
    exact ⟨Subtype.ext h2,Subtype.ext h1⟩

theorem orderedOffsetFace_exists (hxl : 0 < xl) (hyl : 0 < yl)
    (hxr : xl+2*r < n) (hyr : yl+2*r < h) (j : CriticalSquareExit r) :
    ∃ e : OrderedRectMixedBond (orderedRectInside (n := n) (h := h) xl (xl+2*r) yl (yl+2*r)),
      (orderedRectMixedEndpoints e).1 = orderedOffsetSquareEquiv hxr.le hyr.le (criticalExitInner r j) ∧
      (orderedRectMixedEndpoints e).2.val = orderedOffsetExitOuter hxl hyl hxr hyr j := by
  let a := orderedOffsetSquareEquiv hxr.le hyr.le (criticalExitInner r j)
  let b : OrderedRectOuter (orderedRectInside xl (xl+2*r) yl (yl+2*r)) :=
    ⟨orderedOffsetExitOuter hxl hyl hxr hyr j,orderedOffsetExitOuter_not_inside hxl hyl hxr hyr j⟩
  obtain ⟨e,h1,h2⟩ := orderedRectMixed_exists a b (orderedOffsetExit_forward_or_reverse hxl hyl hxr hyr j)
  exact ⟨e,h1,congrArg Subtype.val h2⟩

def orderedOffsetFaceEquiv (hxl : 0 < xl) (hyl : 0 < yl)
    (hxr : xl+2*r < n) (hyr : yl+2*r < h) :
    CriticalSquareExit r ≃
      OrderedRectMixedBond (orderedRectInside (n := n) (h := h) xl (xl+2*r) yl (yl+2*r)) := by
  let f (j) := (orderedOffsetFace_exists hxl hyl hxr hyr j).choose
  have hf (j) := (orderedOffsetFace_exists hxl hyl hxr hyr j).choose_spec
  apply Equiv.ofBijective f
  constructor
  · intro e j he
    apply orderedOffsetExitOuter_injective hxl hyl hxr hyr
    exact (hf e).2.symm.trans ((congrArg (fun x => (orderedRectMixedEndpoints x).2.val) he).trans (hf j).2)
  · intro e
    let a := (orderedRectMixedEndpoints e).1
    let b := (orderedRectMixedEndpoints e).2
    let c := (orderedOffsetSquareEquiv hxr.le hyr.le).symm a
    have hc : orderedOffsetSquare r xl yl hxr.le hyr.le c = a.val :=
      congrArg Subtype.val ((orderedOffsetSquareEquiv hxr.le hyr.le).apply_symm_apply a)
    have ha : orderedRectForward a.val b.val ∨ orderedRectForward b.val a.val := by
      rcases orderedRectMixedEndpoints_eq e with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact .inl (by rw [show a.val = _ from h1,show b.val = _ from h2]; exact orderedRectBond_forward _)
      · exact .inr (by rw [show a.val = _ from h1,show b.val = _ from h2]; exact orderedRectBond_forward _)
    obtain ⟨j,_,hj⟩ := orderedOffsetFaces_complete hxl hyl hxr hyr c b.val b.2
      (by rw [hc]; exact ha)
    refine ⟨j, orderedRectMixedEndpoints_outer_injective xl (xl+2*r) yl (yl+2*r) ?_⟩
    exact Subtype.ext ((hf j).2.trans hj)

theorem orderedOffsetFaceEquiv_endpoints (hxl : 0 < xl) (hyl : 0 < yl)
    (hxr : xl+2*r < n) (hyr : yl+2*r < h) (j : CriticalSquareExit r) :
      (orderedRectMixedEndpoints (orderedOffsetFaceEquiv hxl hyl hxr hyr j)).1 =
        orderedOffsetSquareEquiv hxr.le hyr.le (criticalExitInner r j) ∧
      (orderedRectMixedEndpoints (orderedOffsetFaceEquiv hxl hyl hxr hyr j)).2.val =
        orderedOffsetExitOuter hxl hyl hxr hyr j :=
  (orderedOffsetFace_exists hxl hyl hxr hyr j).choose_spec

end TFIMCKG
