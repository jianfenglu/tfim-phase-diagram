module
public import TFIMCKG.OrderedRectSquarePhysicalBonds
public import TFIMCKG.OrderedPhysicalConflictDegree
public import TFIMCKG.OrderedInsetSquareGeometry

/-! Every true measured square-grid edge has a unique lower/left
anchor and orientation. No loop or nonedge has such an index. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedInsetBondSym (n : ℕ) (e : OrderedRectBond n n) : Sym2 (Site (n+1)) :=
  s(orderedRectBondSrc e,orderedRectBondDst e)

theorem orderedInsetBondSym_injective (n : ℕ) : Function.Injective (orderedInsetBondSym n) := by
  intro e f h
  rcases Sym2.eq_iff.mp h with ⟨hs,hd⟩|⟨hs,hd⟩
  · exact orderedRectBond_eq hs hd
  · exact (orderedRectForward_not_rev (orderedRectBond_forward f) (by
      rw [←hs,←hd]
      exact orderedRectBond_forward e)).elim

theorem orderedInsetBondSym_range_iff (n : ℕ) (e : Sym2 (Site (n+1))) :
    e∈Set.range (orderedInsetBondSym n)↔e∈(tfimCutGraph (n+1) .free).edgeSet := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    change s(x,y)∈Set.range (orderedInsetBondSym n)↔adjacent .free x y=true
    rw [orderedSquare_adjacent_iff_forward]
    constructor
    · rintro ⟨f,h⟩
      rcases Sym2.eq_iff.mp h with ⟨hs,hd⟩|⟨hs,hd⟩
      · exact Or.inl (by rw [←hs,←hd]; exact orderedRectBond_forward f)
      · exact Or.inr (by rw [←hs,←hd]; exact orderedRectBond_forward f)
    · intro h
      rcases h with h|h
      · obtain ⟨f,hs,hd⟩ := orderedRectForward_has_bond h
        exact ⟨f,Sym2.eq_iff.mpr (Or.inl ⟨hs,hd⟩)⟩
      · obtain ⟨f,hs,hd⟩ := orderedRectForward_has_bond h
        exact ⟨f,Sym2.eq_iff.mpr (Or.inr ⟨hs,hd⟩)⟩

def orderedInsetBondAnchor {n : ℕ} : OrderedRectBond n n→(ℕ×ℕ)×Bool
  | .inl (x,y) => ((x.val,y.val),false)
  | .inr (x,y) => ((x.val,y.val),true)

theorem orderedInsetBondAnchor_injective (n : ℕ) :
    Function.Injective (@orderedInsetBondAnchor n) := by
  rintro (⟨x,y⟩|⟨x,y⟩) (⟨u,v⟩|⟨u,v⟩) h
  · exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg (fun a=>a.1.1) h))
      (Fin.ext (congrArg (fun a=>a.1.2) h)))
  · have he := congrArg Prod.snd h
    cases he
  · have he := congrArg Prod.snd h
    cases he
  · exact congrArg Sum.inr (Prod.ext (Fin.ext (congrArg (fun a=>a.1.1) h))
      (Fin.ext (congrArg (fun a=>a.1.2) h)))

def orderedInsetTypedConflict (n A : ℕ) (e : OrderedRectBond n n) :
    Finset (OrderedRectBond n n) :=
  orderedComparisonNeighborhood orderedInsetBondAnchor (2*A+2) e

theorem orderedInsetTypedConflict_card (n A : ℕ) (e : OrderedRectBond n n) :
    (orderedInsetTypedConflict n A e).card≤2*(4*A+5)^2 := by
  have h := orderedComparisonNeighborhood_card orderedInsetBondAnchor
    (orderedInsetBondAnchor_injective n) (2*A+2) e
  simpa [orderedInsetTypedConflict,show 2*(2*A+2)+1=4*A+5 by omega] using h

end TFIMCKG
