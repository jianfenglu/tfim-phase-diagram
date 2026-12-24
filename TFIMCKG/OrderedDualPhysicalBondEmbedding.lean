module
public import TFIMCKG.OrderedDualDistinctPrimalContour

/-! A fitted rectilinear label realizes a genuinely distinct
undirected bond of the measured graph whenever the physical
coordinate chart is injective on the rectangle. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

def orderedPrimalKeyPoints : OrderedPrimalBondKey → (ℕ×ℕ)×(ℕ×ℕ)
  | .inl (x,y) => ((x,y),(x+1,y))
  | .inr (x,y) => ((x,y),(x,y+1))

def orderedPrimalRawKeyEdge (k : OrderedPrimalBondKey) : Sym2 (ℕ×ℕ) :=
  s((orderedPrimalKeyPoints k).1,(orderedPrimalKeyPoints k).2)

theorem orderedPrimalRawKeyEdge_injective : Function.Injective orderedPrimalRawKeyEdge := by
  rintro (⟨x,y⟩|⟨x,y⟩) (⟨u,v⟩|⟨u,v⟩) h <;>
    simp only [orderedPrimalRawKeyEdge,orderedPrimalKeyPoints,Sym2.eq_iff,Prod.mk.injEq] at h
  · rcases h with h|h
    · rcases h with ⟨⟨rfl,rfl⟩,_⟩; rfl
    · omega
  · rcases h with h|h <;> omega
  · rcases h with h|h <;> omega
  · rcases h with h|h
    · rcases h with ⟨⟨rfl,rfl⟩,_⟩; rfl
    · omega

def orderedPrimalRectSites (W H : ℕ) : Set (ℕ×ℕ) := {p | p.1≤W ∧ p.2≤H}

theorem orderedPrimalKeyPoints_mem (W H : ℕ) (k : OrderedPrimalBondKey)
    (hk : orderedPrimalLabelFits W H k) :
    (orderedPrimalKeyPoints k).1∈orderedPrimalRectSites W H ∧
      (orderedPrimalKeyPoints k).2∈orderedPrimalRectSites W H := by
  rcases k with ⟨x,y⟩|⟨x,y⟩ <;> simp [orderedPrimalKeyPoints,orderedPrimalRectSites,
    orderedPrimalLabelFits] at hk ⊢ <;> omega

def orderedPrimalPhysicalKeyEdge {V : Type*} (site : ℕ→ℕ→V) (k : OrderedPrimalBondKey) :
    Sym2 V := Sym2.map (fun p : ℕ×ℕ => site p.1 p.2) (orderedPrimalRawKeyEdge k)

theorem orderedPrimalPhysicalKeyEdge_injOn {V : Type*} (site : ℕ→ℕ→V) (W H : ℕ)
    (hSite : Set.InjOn (fun p : ℕ×ℕ => site p.1 p.2) (orderedPrimalRectSites W H)) :
    Set.InjOn (orderedPrimalPhysicalKeyEdge site) {k | orderedPrimalLabelFits W H k} := by
  intro k hk l hl hEq
  apply orderedPrimalRawKeyEdge_injective
  have hk' := orderedPrimalKeyPoints_mem W H k hk
  have hl' := orderedPrimalKeyPoints_mem W H l hl
  apply Sym2.eq_iff.mpr
  rcases Sym2.eq_iff.mp hEq with ⟨h,h'⟩|⟨h,h'⟩
  · exact Or.inl ⟨hSite hk'.1 hl'.1 h,hSite hk'.2 hl'.2 h'⟩
  · exact Or.inr ⟨hSite hk'.1 hl'.2 h,hSite hk'.2 hl'.1 h'⟩

theorem orderedDual_no_cross_has_distinct_closed_physical_edges {V : Type*}
    (G : SimpleGraph V) (left right : V→Prop) (site : ℕ→ℕ→V)
    (W H : ℕ) (hH : 0<H) (hL : ∀ j≤H,left (site 0 j)) (hR : ∀ j≤H,right (site W j))
    (hSite : Set.InjOn (fun p : ℕ×ℕ => site p.1 p.2) (orderedPrimalRectSites W H))
    (hNo : ¬∃ a b,left a∧right b∧G.Reachable a b) :
    ∃ C : Finset (Sym2 V), H+1≤C.card ∧ ∀ e∈C,e∉G.edgeSet := by
  obtain ⟨T,hT,hB⟩ := orderedDual_no_cross_has_many_distinct_closed_bonds G left right site W H hH hL hR hNo
  let C := T.image (orderedPrimalPhysicalKeyEdge site)
  have hCard : C.card=T.card := by
    apply Finset.card_image_of_injOn
    exact fun k hk l hl he => orderedPrimalPhysicalKeyEdge_injOn site W H hSite (hB k hk).1 (hB l hl).1 he
  refine ⟨C,hT.trans_eq hCard.symm,?_⟩
  intro e he
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp he
  have hc := (hB k hk).2
  rcases k with ⟨x,y⟩|⟨x,y⟩
  · exact hc
  · exact hc

end TFIMCKG
