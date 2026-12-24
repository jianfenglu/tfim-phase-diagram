module
public import TFIMCKG.OrderedRectSpatial
public import TFIMCKG.OrderedGhostPhysicalContinuum

/-! Concrete finite spatial charts for arbitrary interior boxes in the
actual free rectangle. Strictly positive spatial coupling suffices to
wire every exterior column to any exterior positive field column. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical
set_option maxHeartbeats 1200000

variable {n h : ℕ}

abbrev OrderedRectCore (P : OrderedRectSite n h → Prop) := {a // P a}
abbrev OrderedRectOuter (P : OrderedRectSite n h → Prop) := {a // ¬ P a}
abbrev OrderedRectSame (P : OrderedRectSite n h → Prop) :=
  {e : OrderedRectBond n h // P (orderedRectBondSrc e) ↔ P (orderedRectBondDst e)}
abbrev OrderedRectInsideBond (P : OrderedRectSite n h → Prop) :=
  {e : OrderedRectSame P // P (orderedRectBondSrc e.1)}
abbrev OrderedRectOutsideBond (P : OrderedRectSite n h → Prop) :=
  {e : OrderedRectSame P // ¬ P (orderedRectBondSrc e.1)}
abbrev OrderedRectMixedBond (P : OrderedRectSite n h → Prop) :=
  {e : OrderedRectBond n h // ¬ (P (orderedRectBondSrc e) ↔ P (orderedRectBondDst e))}

def orderedRectSplitEdgeEquiv (P : OrderedRectSite n h → Prop) :
    (OrderedRectInsideBond P ⊕ OrderedRectOutsideBond P) ⊕ OrderedRectMixedBond P ≃
      OrderedRectBond n h :=
  (Equiv.sumCongr (Equiv.sumCompl (fun e : OrderedRectSame P => P (orderedRectBondSrc e.1)))
    (Equiv.refl _)).trans (Equiv.sumCompl (fun e : OrderedRectBond n h =>
      P (orderedRectBondSrc e) ↔ P (orderedRectBondDst e)))

def orderedRectInnerSrc {P : OrderedRectSite n h → Prop} (e : OrderedRectInsideBond P) : OrderedRectCore P :=
  ⟨orderedRectBondSrc e.1.1,e.2⟩

def orderedRectInnerDst {P : OrderedRectSite n h → Prop} (e : OrderedRectInsideBond P) : OrderedRectCore P :=
  ⟨orderedRectBondDst e.1.1,e.1.2.mp e.2⟩

def orderedRectOuterSrc {P : OrderedRectSite n h → Prop} (e : OrderedRectOutsideBond P) : OrderedRectOuter P :=
  ⟨orderedRectBondSrc e.1.1,e.2⟩

def orderedRectOuterDst {P : OrderedRectSite n h → Prop} (e : OrderedRectOutsideBond P) : OrderedRectOuter P :=
  ⟨orderedRectBondDst e.1.1,fun h => e.2 (e.1.2.mpr h)⟩

def orderedRectMixedEndpoints {P : OrderedRectSite n h → Prop} (e : OrderedRectMixedBond P) :
    OrderedRectCore P × OrderedRectOuter P :=
  if hs : P (orderedRectBondSrc e.1) then
      (⟨orderedRectBondSrc e.1,hs⟩,⟨orderedRectBondDst e.1,fun hd => e.2 (iff_of_true hs hd)⟩)
    else
      (⟨orderedRectBondDst e.1,by
          by_contra hd
          exact e.2 (iff_of_false hs hd)⟩,⟨orderedRectBondSrc e.1,hs⟩)

theorem orderedRectMixedEndpoints_eq {P : OrderedRectSite n h → Prop} (e : OrderedRectMixedBond P) :
    let p := (orderedRectMixedEndpoints e).1.val
    let q := (orderedRectMixedEndpoints e).2.val
    (p = orderedRectBondSrc e.1 ∧ q = orderedRectBondDst e.1) ∨
      (p = orderedRectBondDst e.1 ∧ q = orderedRectBondSrc e.1) := by
  dsimp only [orderedRectMixedEndpoints]
  split_ifs
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem orderedRectMixedEndpoints_outer_injective (xl xr yl yr : ℕ) :
    Function.Injective (fun e : OrderedRectMixedBond (orderedRectInside (n := n) (h := h) xl xr yl yr) =>
      (orderedRectMixedEndpoints e).2) := by
  intro e f hq
  have hq' := congrArg Subtype.val hq
  have hN (v : OrderedRectMixedBond (orderedRectInside (n := n) (h := h) xl xr yl yr)) :
      orderedRectForward (orderedRectMixedEndpoints v).2.val (orderedRectMixedEndpoints v).1.val ∨
        orderedRectForward (orderedRectMixedEndpoints v).1.val (orderedRectMixedEndpoints v).2.val := by
    rcases orderedRectMixedEndpoints_eq v with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inr (by rw [h1,h2]; exact orderedRectBond_forward v.1)
    · exact Or.inl (by rw [h1,h2]; exact orderedRectBond_forward v.1)
  have hf := hN f
  rw [←hq'] at hf
  have hp : (orderedRectMixedEndpoints e).1.val = (orderedRectMixedEndpoints f).1.val :=
    orderedRectInside_neighbor_unique (orderedRectMixedEndpoints e).2.property
      (orderedRectMixedEndpoints e).1.property (orderedRectMixedEndpoints f).1.property (hN e) hf
  apply Subtype.ext
  rcases orderedRectMixedEndpoints_eq e with ⟨e1,e2⟩|⟨e1,e2⟩ <;>
    rcases orderedRectMixedEndpoints_eq f with ⟨f1,f2⟩|⟨f1,f2⟩
  · exact orderedRectBond_eq (e1.symm.trans (hp.trans f1)) (e2.symm.trans (hq'.trans f2))
  · have hr : orderedRectForward (orderedRectBondDst e.1) (orderedRectBondSrc e.1) := by
      rw [← e2,← e1,hq',hp,f2,f1]
      exact orderedRectBond_forward f.1
    exact False.elim (orderedRectForward_not_rev (orderedRectBond_forward e.1) hr)
  · have hr : orderedRectForward (orderedRectBondDst e.1) (orderedRectBondSrc e.1) := by
      rw [← e1,← e2,hp,hq',f1,f2]
      exact orderedRectBond_forward f.1
    exact False.elim (orderedRectForward_not_rev (orderedRectBond_forward e.1) hr)
  · exact orderedRectBond_eq (e2.symm.trans (hq'.trans f2)) (e1.symm.trans (hp.trans f1))

theorem orderedRectSplit_incidence (P : OrderedRectSite n h → Prop) :
    orderedIncidenceIso (Equiv.sumCompl P) (orderedRectSplitEdgeEquiv P)
      (orderedGhostPhysSrc orderedRectInnerSrc orderedRectOuterSrc (fun e => (orderedRectMixedEndpoints e).1))
      (orderedGhostPhysDst orderedRectInnerDst orderedRectOuterDst (fun e => (orderedRectMixedEndpoints e).2))
      orderedRectBondSrc orderedRectBondDst := by
  rintro ((e|e)|e)
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact orderedRectMixedEndpoints_eq e

theorem orderedRectOutsideBond_connected (xl xr yl yr : ℕ) (hx : 0 < xl) (hy : 0 < yl)
    (K : ℝ) (hK : 0 < K) (a b : OrderedRectOuter (orderedRectInside (n := n) (h := h) xl xr yl yr)) :
    fkIntrinsicConnected orderedRectOuterSrc orderedRectOuterDst
      (fun _ => decide (0 < K)) a b := by
  let P := orderedRectInside (n := n) (h := h) xl xr yl yr
  have hh (x y : OrderedRectSite n h)
      (hw : orderedRectExteriorPath (orderedRectExterior xl xr yl yr) x y) :
      ((¬ P x) ↔ (¬ P y)) ∧ ∀ (hx' : ¬ P x) (hy' : ¬ P y),
        fkIntrinsicConnected (orderedRectOuterSrc (P := P)) orderedRectOuterDst
          (fun _ => decide (0 < K)) ⟨x,hx'⟩ ⟨y,hy'⟩ := by
    induction hw with
    | refl x =>
      exact ⟨Iff.rfl,fun _ _ => Relation.EqvGen.refl _⟩
    | rel x y hr =>
      obtain ⟨hx',hy',hs⟩ := hr
      have hxIn : ¬ P x := (orderedRectExterior_iff_not_inside x).mp hx'
      have hyIn : ¬ P y := (orderedRectExterior_iff_not_inside y).mp hy'
      obtain ⟨e,he,he'⟩ := orderedRectForward_has_bond (show orderedRectForward x y from hs)
      have e0 : ¬ P (orderedRectBondSrc e) := he ▸ hxIn
      have e1 : ¬ P (orderedRectBondDst e) := he' ▸ hyIn
      let e' : OrderedRectOutsideBond P := ⟨⟨e,iff_of_false e0 e1⟩,e0⟩
      refine ⟨iff_of_true hxIn hyIn, fun _ _ => Relation.EqvGen.rel _ _ ?_⟩
      exact ⟨e',by simp [hK],Subtype.ext he,Subtype.ext he'⟩
    | symm x y _ ih =>
      exact ⟨ih.1.symm,fun h1 h2 => Relation.EqvGen.symm _ _ (ih.2 h2 h1)⟩
    | trans x y z _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.trans ih₂.1,fun h1 h2 => Relation.EqvGen.trans _ _ _
        (ih₁.2 h1 (ih₁.1.mp h1)) (ih₂.2 (ih₁.1.mp h1) h2)⟩
  exact (hh a.1 b.1 (orderedRectExterior_connected hx hy
    ((orderedRectExterior_iff_not_inside a.1).mpr a.2)
    ((orderedRectExterior_iff_not_inside b.1).mpr b.2))).2 a.2 b.2

/-- A chart generated from raw coordinates, not an assumed
identification of finite or infinite Gibbs laws. -/
def orderedRectPhysicalChart {H : Type} [Fintype H] (line : H → OrderedRectSite n h) (j k : H)
    (K : ℝ) (hK : 0 < K) (S : OrderedRectSite n h → Prop)
    (xl xr yl yr : ℕ) (hx : 0 < xl) (hy : 0 < yl)
    (hj : orderedRectInside xl xr yl yr (line j))
    (hk : ¬ orderedRectInside xl xr yl yr (line k))
    (hsep : ∀ x, orderedRectInside xl xr yl yr x → ¬ S x) :
    OrderedStripLocalChart orderedRectBondSrc orderedRectBondDst line (fun _ => K) S j where
  Core := OrderedRectCore (orderedRectInside xl xr yl yr)
  Outer := OrderedRectOuter (orderedRectInside xl xr yl yr)
  Inside := OrderedRectInsideBond (orderedRectInside xl xr yl yr)
  Outside := OrderedRectOutsideBond (orderedRectInside xl xr yl yr)
  Face := OrderedRectMixedBond (orderedRectInside xl xr yl yr)
  CoreLine := {x : H // orderedRectInside xl xr yl yr (line x)}
  OuterLine := {x : H // ¬ orderedRectInside xl xr yl yr (line x)}
  coreFinite := inferInstance
  outerFinite := inferInstance
  insideFinite := inferInstance
  outsideFinite := inferInstance
  faceFinite := inferInstance
  coreLineFinite := inferInstance
  outerLineFinite := inferInstance
  vIso := Equiv.sumCompl (orderedRectInside xl xr yl yr)
  eIso := orderedRectSplitEdgeEquiv (orderedRectInside xl xr yl yr)
  hIso := Equiv.sumCompl (fun x => orderedRectInside xl xr yl yr (line x))
  src := orderedRectInnerSrc
  dst := orderedRectInnerDst
  srcOuter := orderedRectOuterSrc
  dstOuter := orderedRectOuterDst
  srcFace := fun e => (orderedRectMixedEndpoints e).1
  dstFace := fun e => (orderedRectMixedEndpoints e).2
  coreField := fun x => ⟨line x.1,x.2⟩
  outerField := fun x => ⟨line x.1,x.2⟩
  faceUnique := orderedRectMixedEndpoints_outer_injective xl xr yl yr
  incidence := orderedRectSplit_incidence (orderedRectInside xl xr yl yr)
  fieldIncidence := by rintro (x|x) <;> rfl
  separated := fun x => hsep x.1 x.2
  test := ⟨j,hj⟩
  testIndex := rfl
  target := ⟨k,hk⟩
  outsidePaths := fun x => orderedRectOutsideBond_connected xl xr yl yr hx hy K hK x ⟨line k,hk⟩

end TFIMCKG
