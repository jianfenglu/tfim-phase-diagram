module
public import TFIMCKG.OrderedDualRectInterface

/-! Every canonically directed dual link names an actual primal
bond. Its endpoints can be recovered from that bond's orientation
and coordinates, so two different dual links cannot spend one bond. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

abbrev OrderedPrimalBondKey := (ℕ×ℕ)⊕(ℕ×ℕ)
abbrev OrderedDualVertexTag := Bool⊕(ℕ×ℕ)

def orderedDualTag {W H : ℕ} : OrderedDualRectVertex W H→OrderedDualVertexTag
  | .inl b => .inl b
  | .inr (x,y) => .inr (x.val,y.val)

theorem orderedDualTag_injective (W H : ℕ) :
    Function.Injective (@orderedDualTag W H) := by
  rintro (b|⟨x,y⟩) (c|⟨u,v⟩) h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · have h' := Sum.inr.inj h
    exact congrArg Sum.inr (Prod.ext (Fin.ext (congrArg Prod.fst h')) (Fin.ext (congrArg Prod.snd h')))

def orderedDualDecodeBondLabels (H : ℕ) : OrderedPrimalBondKey→OrderedDualVertexTag×OrderedDualVertexTag
  | .inl (x,y) =>
      ((if y=0 then .inl false else .inr (x,y-1)),
       (if y=H then .inl true else .inr (x,y)))
  | .inr (x,y) => (.inr (x-1,y),.inr (x,y))

def orderedPrimalLabelIsCut (f : ℕ→ℕ→Bool) : OrderedPrimalBondKey→Prop
  | .inl (x,y) => f x y≠f (x+1) y
  | .inr (x,y) => f x y≠f x (y+1)

def orderedPrimalLabelFits (W H : ℕ) : OrderedPrimalBondKey→Prop
  | .inl (x,y) => x<W ∧ y≤H
  | .inr (x,y) => x≤W ∧ y<H

theorem orderedDualForward_canonical_primal_bond (W H : ℕ) (f : ℕ→ℕ→Bool)
    {z z' : OrderedDualRectVertex W H} (h : orderedDualRectForward W H f z z') :
    ∃ k : OrderedPrimalBondKey, orderedPrimalLabelFits W H k ∧ orderedPrimalLabelIsCut f k ∧
      orderedDualDecodeBondLabels H k=(orderedDualTag z,orderedDualTag z') := by
  rcases z with b|⟨x,y⟩ <;> rcases z' with c|⟨u,v⟩
  · cases b <;> cases c <;> exact h.elim
  · cases b
    · have hv : v.val=0 := h.1
      have hH : H≠0 := by have := v.isLt; omega
      exact ⟨.inl (u.val,0),⟨u.isLt,Nat.zero_le _⟩,h.2,by
        simp [orderedDualDecodeBondLabels,orderedDualTag,hv,Ne.symm hH]⟩
    · exact h.elim
  · cases c
    · exact h.elim
    · have hy : y.val+1=H := h.1
      have hH : H≠0 := by omega
      exact ⟨.inl (x.val,H),⟨x.isLt,le_rfl⟩,h.2,by
        simp [orderedDualDecodeBondLabels,orderedDualTag,hH]
        omega⟩
  · rcases h with ⟨hu,hv,hC⟩|⟨hu,hv,hC⟩
    · refine ⟨.inr (u.val,y.val),⟨u.isLt.le,y.isLt⟩,hC,?_⟩
      have hu' : u.val-1=x.val := by omega
      simp [orderedDualDecodeBondLabels,orderedDualTag,hu',hv]
    · refine ⟨.inl (x.val,v.val),⟨x.isLt,v.isLt.le⟩,hC,?_⟩
      have hv' : v.val-1=y.val := by omega
      have hv₀ : v.val≠0 := by omega
      simp [orderedDualDecodeBondLabels,orderedDualTag,hv',hv₀,v.isLt.ne,hu]

def orderedDualLabelSpec (W H : ℕ) (f : ℕ→ℕ→Bool)
    (e : Sym2 (OrderedDualRectVertex W H)) (k : OrderedPrimalBondKey) : Prop :=
  orderedPrimalLabelFits W H k ∧ orderedPrimalLabelIsCut f k ∧
    Sym2.map (@orderedDualTag W H) e =
      s((orderedDualDecodeBondLabels H k).1,(orderedDualDecodeBondLabels H k).2)

theorem orderedDual_has_label (W H : ℕ) (f : ℕ→ℕ→Bool)
    (e : (orderedDualRectGraph W H f).edgeSet) :
    ∃ k, orderedDualLabelSpec W H f e.val k := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    change (orderedDualRectGraph W H f).Adj x y at he
    rcases he with hp|hp
    · obtain ⟨k,hf,hc,hd⟩ := orderedDualForward_canonical_primal_bond W H f hp
      exact ⟨k,hf,hc,by simp [hd]⟩
    · obtain ⟨k,hf,hc,hd⟩ := orderedDualForward_canonical_primal_bond W H f hp
      exact ⟨k,hf,hc,by simpa [hd] using (Sym2.eq_swap : s(orderedDualTag x,orderedDualTag y) =
          s(orderedDualTag y,orderedDualTag x))⟩

def orderedDualChosenPrimal (W H : ℕ) (f : ℕ→ℕ→Bool) :
    (orderedDualRectGraph W H f).edgeSet→OrderedPrimalBondKey :=
  fun e => Classical.choose (orderedDual_has_label W H f e)

theorem orderedDualChosenPrimal_spec (W H : ℕ) (f : ℕ→ℕ→Bool)
    (e : (orderedDualRectGraph W H f).edgeSet) :
    orderedDualLabelSpec W H f e.val (orderedDualChosenPrimal W H f e) :=
  Classical.choose_spec (orderedDual_has_label W H f e)

theorem orderedDualChosenPrimal_injective (W H : ℕ) (f : ℕ→ℕ→Bool) :
    Function.Injective (orderedDualChosenPrimal W H f) := by
  intro e e' he
  have hs := (orderedDualChosenPrimal_spec W H f e).2.2
  have ht := (orderedDualChosenPrimal_spec W H f e').2.2
  rw [he] at hs
  apply Subtype.ext
  exact Sym2.map.injective (orderedDualTag_injective W H) (hs.trans ht.symm)

end TFIMCKG
