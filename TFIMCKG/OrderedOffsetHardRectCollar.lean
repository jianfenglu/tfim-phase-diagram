module
public import TFIMCKG.OrderedOffsetRectCore
public import TFIMCKG.OrderedRectActualSignedDLR

/-! The literal four-sided hard-pin collar is exactly the mixed bonds
of an arbitrary translated rectangular core inside a strictly larger
ambient rectangle. There are no added corner fields. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {N H n h xl yl : ℕ}

def orderedOffsetHardRectOuter (hxl : 0<xl) (hyl : 0<yl)
    (hxr : xl+n<N) (hyr : yl+h<H) : OrderedHardPinRectCollar n h→OrderedRectSite N H
  | .inl (b,i) => (⟨xl+i.val,by have := i.isLt; omega⟩,
      ⟨if b then yl+h+1 else yl-1,by cases b <;> simp <;> omega⟩)
  | .inr (b,j) => (⟨if b then xl+n+1 else xl-1,by cases b <;> simp <;> omega⟩,
      ⟨yl+j.val,by have := j.isLt; omega⟩)

theorem orderedOffsetHardRectOuter_outside (hxl : 0<xl) (hyl : 0<yl)
    (hxr : xl+n<N) (hyr : yl+h<H) (j : OrderedHardPinRectCollar n h) :
    ¬ orderedRectInside xl (xl+n) yl (yl+h) (orderedOffsetHardRectOuter hxl hyl hxr hyr j) := by
  rcases j with ⟨b,i⟩|⟨b,i⟩ <;>
    cases b <;> simp [orderedRectInside,orderedOffsetHardRectOuter] <;> omega

theorem orderedOffsetHardRectOuter_injective (hxl : 0<xl) (hyl : 0<yl)
    (hxr : xl+n<N) (hyr : yl+h<H) :
    Function.Injective (orderedOffsetHardRectOuter hxl hyl hxr hyr) := by
  rintro (⟨b,i⟩|⟨b,i⟩) (⟨c,j⟩|⟨c,j⟩) he <;>
    have h1 := congrArg (fun z : OrderedRectSite N H=>z.1.val) he <;>
    have h2 := congrArg (fun z : OrderedRectSite N H=>z.2.val) he <;>
    have hi := i.isLt <;> have hj := j.isLt <;> cases b <;> cases c <;>
    simp only [orderedOffsetHardRectOuter,Bool.false_eq_true,ite_false,ite_true] at h1 h2
  all_goals try solve | exfalso; omega
  all_goals
    have hij : i = j := Fin.ext (by omega)
    rw [hij]

theorem orderedOffsetHardRectFace_neighbor (hxl : 0<xl) (hyl : 0<yl)
    (hxr : xl+n<N) (hyr : yl+h<H) (j : OrderedHardPinRectCollar n h) :
    let p := orderedOffsetRect n h xl yl hxr.le hyr.le (orderedHardPinRectCollarSite n h j)
    let q := orderedOffsetHardRectOuter hxl hyl hxr hyr j
    orderedRectForward p q ∨ orderedRectForward q p := by
  rcases j with ⟨b,i⟩|⟨b,i⟩ <;> cases b <;>
    simp [orderedRectForward, Fin.ext_iff, orderedOffsetRect, orderedHardPinRectCollarSite,
      orderedPinRectRow, orderedOffsetHardRectOuter] <;> omega

theorem orderedOffsetHardRectFace_complete (hxl : 0<xl) (hyl : 0<yl)
    (hxr : xl+n<N) (hyr : yl+h<H) (p : OrderedRectSite n h) (q : OrderedRectSite N H)
    (hq : ¬ orderedRectInside xl (xl+n) yl (yl+h) q)
    (he : orderedRectForward (orderedOffsetRect n h xl yl hxr.le hyr.le p) q ∨
      orderedRectForward q (orderedOffsetRect n h xl yl hxr.le hyr.le p)) :
    ∃ j : OrderedHardPinRectCollar n h, orderedHardPinRectCollarSite n h j=p ∧
      orderedOffsetHardRectOuter hxl hyl hxr hyr j=q := by
  have hp₁ := p.1.isLt
  have hp₂ := p.2.isLt
  unfold orderedRectInside at hq
  simp only [orderedRectForward,Fin.ext_iff,orderedOffsetRect,Function.Embedding.coeFn_mk] at he
  rcases he with (⟨h1,h2⟩|⟨h1,h2⟩)|(⟨h1,h2⟩|⟨h1,h2⟩)
  · have ha : p.2.val=h := by omega
    refine ⟨.inl (true,p.1),?_,?_⟩
    · apply Prod.ext <;> apply Fin.ext <;> simp [orderedHardPinRectCollarSite,orderedPinRectRow,ha]
    · apply Prod.ext <;> apply Fin.ext <;> simp [orderedOffsetHardRectOuter] <;> omega
  · have ha : p.1.val=n := by omega
    refine ⟨.inr (true,p.2),?_,?_⟩
    · apply Prod.ext <;> apply Fin.ext <;> simp [orderedHardPinRectCollarSite,ha]
    · apply Prod.ext <;> apply Fin.ext <;> simp [orderedOffsetHardRectOuter] <;> omega
  · have ha : p.2.val=0 := by omega
    refine ⟨.inl (false,p.1),?_,?_⟩
    · apply Prod.ext <;> apply Fin.ext <;> simp [orderedHardPinRectCollarSite,orderedPinRectRow,ha]
    · apply Prod.ext <;> apply Fin.ext <;> simp [orderedOffsetHardRectOuter] <;> omega
  · have ha : p.1.val=0 := by omega
    refine ⟨.inr (false,p.2),?_,?_⟩
    · apply Prod.ext <;> apply Fin.ext <;> simp [orderedHardPinRectCollarSite,ha]
    · apply Prod.ext <;> apply Fin.ext <;> simp [orderedOffsetHardRectOuter] <;> omega

theorem orderedOffsetHardRectFace_exists (hxl : 0 < xl) (hyl : 0 < yl)
    (hxr : xl+n < N) (hyr : yl+h < H) (j : OrderedHardPinRectCollar n h) :
    ∃ e : OrderedRectMixedBond (orderedRectInside (n := N) (h := H) xl (xl+n) yl (yl+h)),
      (orderedRectMixedEndpoints e).1 = orderedOffsetRectEquiv hxr.le hyr.le (orderedHardPinRectCollarSite n h j) ∧
      (orderedRectMixedEndpoints e).2.val = orderedOffsetHardRectOuter hxl hyl hxr hyr j := by
  let a := orderedOffsetRectEquiv hxr.le hyr.le (orderedHardPinRectCollarSite n h j)
  let b : OrderedRectOuter (orderedRectInside xl (xl+n) yl (yl+h)) :=
    ⟨orderedOffsetHardRectOuter hxl hyl hxr hyr j,orderedOffsetHardRectOuter_outside hxl hyl hxr hyr j⟩
  obtain ⟨e,h1,h2⟩ := orderedRectMixed_exists a b (orderedOffsetHardRectFace_neighbor hxl hyl hxr hyr j)
  exact ⟨e,h1,congrArg Subtype.val h2⟩

def orderedOffsetHardRectFaceEquiv (hxl : 0 < xl) (hyl : 0 < yl)
    (hxr : xl+n < N) (hyr : yl+h < H) :
    OrderedHardPinRectCollar n h ≃
      OrderedRectMixedBond (orderedRectInside (n := N) (h := H) xl (xl+n) yl (yl+h)) := by
  let f (j) := (orderedOffsetHardRectFace_exists hxl hyl hxr hyr j).choose
  have hf (j) := (orderedOffsetHardRectFace_exists hxl hyl hxr hyr j).choose_spec
  apply Equiv.ofBijective f
  constructor
  · intro e j he
    apply orderedOffsetHardRectOuter_injective hxl hyl hxr hyr
    exact (hf e).2.symm.trans ((congrArg (fun x => (orderedRectMixedEndpoints x).2.val) he).trans (hf j).2)
  · intro e
    let a := (orderedRectMixedEndpoints e).1
    let b := (orderedRectMixedEndpoints e).2
    let c := (orderedOffsetRectEquiv hxr.le hyr.le).symm a
    have hc : orderedOffsetRect n h xl yl hxr.le hyr.le c = a.val :=
      congrArg Subtype.val ((orderedOffsetRectEquiv hxr.le hyr.le).apply_symm_apply a)
    have ha : orderedRectForward a.val b.val ∨ orderedRectForward b.val a.val := by
      rcases orderedRectMixedEndpoints_eq e with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact .inl (by rw [show a.val = _ from h1,show b.val = _ from h2]; exact orderedRectBond_forward _)
      · exact .inr (by rw [show a.val = _ from h1,show b.val = _ from h2]; exact orderedRectBond_forward _)
    obtain ⟨j,_,hj⟩ := orderedOffsetHardRectFace_complete hxl hyl hxr hyr c b.val b.2
      (by rw [hc]; exact ha)
    refine ⟨j, orderedRectMixedEndpoints_outer_injective xl (xl+n) yl (yl+h) ?_⟩
    exact Subtype.ext ((hf j).2.trans hj)

theorem orderedOffsetHardRectFaceEquiv_endpoints (hxl : 0 < xl) (hyl : 0 < yl)
    (hxr : xl+n < N) (hyr : yl+h < H) (j : OrderedHardPinRectCollar n h) :
      (orderedRectMixedEndpoints (orderedOffsetHardRectFaceEquiv hxl hyl hxr hyr j)).1 =
        orderedOffsetRectEquiv hxr.le hyr.le (orderedHardPinRectCollarSite n h j) ∧
      (orderedRectMixedEndpoints (orderedOffsetHardRectFaceEquiv hxl hyl hxr hyr j)).2.val =
        orderedOffsetHardRectOuter hxl hyl hxr hyr j :=
  (orderedOffsetHardRectFace_exists hxl hyl hxr hyr j).choose_spec

end TFIMCKG
