module
public import TFIMCKG.DisorderedConditionalTrotterChart
/-! Canonical actual touched-bond chart for an arbitrary free set P
and retained pin set T. Each crossing is oriented from the free side,
then assigned to either T or its complement; no edges are duplicated. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {L : ℕ}

abbrev DisorderedTouchedIndex (b : Boundary) (U : Finset (Site L)) (P : Finset U) :=
  {e // e∈disorderedTouchedBonds b (P.image Subtype.val)}

def disorderedTouchedActual {b : Boundary} {U : Finset (Site L)} {P : Finset U}
    (e : DisorderedTouchedIndex b U P) : {e // e∈bonds L b} :=
  ⟨e.1,(Finset.mem_filter.mp e.2).1⟩

theorem disorderedTouchedActual_injective {b : Boundary} {U : Finset (Site L)} {P : Finset U} :
    Function.Injective (disorderedTouchedActual (b:=b) (U:=U) (P:=P)) :=
  fun _ _ h=>Subtype.ext (congrArg (fun z : {e // e∈bonds L b}=>z.val) h)

theorem disorderedTouched_has_free {b : Boundary} {U : Finset (Site L)} {P : Finset U}
    (e : DisorderedTouchedIndex b U P) :
    ∃ x : P,x.1.1∈e.1 := by
  classical
  have hn := (Finset.mem_filter.mp e.2).2
  by_contra! h
  apply hn
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy'
  exact h ⟨u,hu⟩ hy

variable (b : Boundary) (U : Finset (Site L)) (P : Finset U)
    (hSep : ∀ e∈disorderedTouchedBonds b (P.image Subtype.val),e⊆U)

def disorderedTouchedLeft (e : DisorderedTouchedIndex b U P) : U :=
  let x := (fkSpatialEdgePair (disorderedTouchedActual e)).1
  ⟨x,hSep e.1 e.2 (by change x∈(disorderedTouchedActual e).val; rw [fkSpatialEdgePair_unordered]; simp [x])⟩

def disorderedTouchedRight (e : DisorderedTouchedIndex b U P) : U :=
  let x := (fkSpatialEdgePair (disorderedTouchedActual e)).2
  ⟨x,hSep e.1 e.2 (by change x∈(disorderedTouchedActual e).val; rw [fkSpatialEdgePair_unordered]; simp [x])⟩

theorem disorderedTouched_pair (e : DisorderedTouchedIndex b U P) :
    e.1={ (disorderedTouchedLeft b U P hSep e).1,(disorderedTouchedRight b U P hSep e).1 } :=
  fkSpatialEdgePair_unordered (disorderedTouchedActual e)

theorem disorderedTouched_mem_one (e : DisorderedTouchedIndex b U P) :
    disorderedTouchedLeft b U P hSep e∈P ∨ disorderedTouchedRight b U P hSep e∈P := by
  obtain ⟨x,hx⟩ := disorderedTouched_has_free e
  rw [disorderedTouched_pair b U P hSep e] at hx
  rcases Finset.mem_insert.mp hx with hl|hr
  · have hh : x.1=disorderedTouchedLeft b U P hSep e := Subtype.ext hl
    exact Or.inl (hh ▸ x.2)
  · have hh : x.1=disorderedTouchedRight b U P hSep e := Subtype.ext (Finset.mem_singleton.mp hr)
    exact Or.inr (hh ▸ x.2)

def disorderedTouchedIsInner (e : DisorderedTouchedIndex b U P) : Prop :=
  disorderedTouchedLeft b U P hSep e∈P ∧ disorderedTouchedRight b U P hSep e∈P

abbrev DisorderedTouchedInner :=
  {e : DisorderedTouchedIndex b U P // disorderedTouchedIsInner b U P hSep e}
abbrev DisorderedTouchedCross :=
  {e : DisorderedTouchedIndex b U P // ¬disorderedTouchedIsInner b U P hSep e}

def disorderedTouchedIn (e : DisorderedTouchedCross b U P hSep) : P :=
  if h : disorderedTouchedLeft b U P hSep e.1∈P then ⟨_,h⟩
  else ⟨_,(disorderedTouched_mem_one b U P hSep e.1).resolve_left h⟩

def disorderedTouchedOut (e : DisorderedTouchedCross b U P hSep) : SpinOutside P :=
  if h : disorderedTouchedLeft b U P hSep e.1∈P then ⟨_,fun hg=>e.2 ⟨h,hg⟩⟩
  else ⟨_,h⟩

theorem disorderedTouched_cross_pair (e : DisorderedTouchedCross b U P hSep) :
    e.1.1={ (disorderedTouchedIn b U P hSep e).1.1,(disorderedTouchedOut b U P hSep e).1.1 } := by
  unfold disorderedTouchedIn disorderedTouchedOut
  by_cases h : disorderedTouchedLeft b U P hSep e.1∈P
  · simpa only [dite_eq_left h] using disorderedTouched_pair b U P hSep e.1
  · simpa only [dite_eq_right h,Finset.pair_comm] using disorderedTouched_pair b U P hSep e.1

abbrev DisorderedTouchedPins (T : Finset U) :=
  {e : DisorderedTouchedCross b U P hSep // (disorderedTouchedOut b U P hSep e).1∈T}
abbrev DisorderedTouchedCollar (T : Finset U) :=
  {e : DisorderedTouchedCross b U P hSep // (disorderedTouchedOut b U P hSep e).1∉T}

def disorderedTouchedLedger (T : Finset U) :
    DisorderedTouchedInner b U P hSep ⊕
      (DisorderedTouchedPins b U P hSep T ⊕ DisorderedTouchedCollar b U P hSep T) ≃
        DisorderedTouchedIndex b U P :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCompl (fun e : DisorderedTouchedCross b U P hSep=>
    (disorderedTouchedOut b U P hSep e).1∈T))).trans
    (Equiv.sumCompl (disorderedTouchedIsInner b U P hSep))

theorem disorderedTouchedLedger_inner (T : Finset U) (e : DisorderedTouchedInner b U P hSep) :
    ((disorderedTouchedLedger b U P hSep T) (.inl e)).1=
      {(disorderedTouchedLeft b U P hSep e.1).1,(disorderedTouchedRight b U P hSep e.1).1} := by
  change e.1.1=_
  exact disorderedTouched_pair b U P hSep e.1

theorem disorderedTouchedLedger_pin (T : Finset U) (e : DisorderedTouchedPins b U P hSep T) :
    ((disorderedTouchedLedger b U P hSep T) (.inr (.inl e))).1=
      {(disorderedTouchedIn b U P hSep e.1).1.1,(disorderedTouchedOut b U P hSep e.1).1.1} := by
  change e.1.1.1=_
  exact disorderedTouched_cross_pair b U P hSep e.1

theorem disorderedTouchedLedger_collar (T : Finset U) (e : DisorderedTouchedCollar b U P hSep T) :
    ((disorderedTouchedLedger b U P hSep T) (.inr (.inr e))).1=
      {(disorderedTouchedIn b U P hSep e.1).1.1,(disorderedTouchedOut b U P hSep e.1).1.1} := by
  change e.1.1.1=_
  exact disorderedTouched_cross_pair b U P hSep e.1

end TFIMCKG
