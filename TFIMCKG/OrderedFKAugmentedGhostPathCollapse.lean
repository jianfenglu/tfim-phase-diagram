module
public import TFIMCKG.OrderedFKCenteredHaloPathCollapse

/-! Exact paths of the native augmented ghost graph after its pinned
whole ghost column is collapsed. A temporal dummy ghost edge never
contributes to a physical connection. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]

def orderedAugmentedGhostPins (V : Type*) (M : ℕ) : Set (GraphFKVertex (V⊕Unit) M) :=
  Prod.fst ⁻¹' {Sum.inr ()}

def orderedAugmentedGhostCollapse {M : ℕ} :
    GraphFKVertex (V⊕Unit) M→GhostTrotterVertex V M
  | (.inl x,t)=>.inl (x,t)
  | (.inr _,_)=>.inr ()

def orderedAugmentedGhostQuotientIso (V : Type*) (M : ℕ) :
    OrderedWireQuotientVertex (orderedAugmentedGhostPins V M) ≃ GhostTrotterVertex V M where
  toFun := Sum.elim (fun z=>orderedAugmentedGhostCollapse z.val) (fun _=>.inr ())
  invFun := fun
    | .inl (x,t)=>.inl ⟨(.inl x,t),by simp [orderedAugmentedGhostPins]⟩
    | .inr _=>.inr ()
  left_inv := by
    rintro (⟨⟨(x|⟨⟩),t⟩,hx⟩|⟨⟩)
    · rfl
    · exact (hx (by simp [orderedAugmentedGhostPins])).elim
    · rfl
  right_inv := by
    rintro (⟨x,t⟩|⟨⟩) <;> rfl

theorem orderedAugmentedGhostQuotientIso_collapse (V : Type*) (M : ℕ)
    (z : GraphFKVertex (V⊕Unit) M) :
    orderedAugmentedGhostQuotientIso V M (orderedWireCollapse (orderedAugmentedGhostPins V M) z)=
      orderedAugmentedGhostCollapse z := by
  rcases z with ⟨(x|⟨⟩),t⟩ <;> simp [orderedAugmentedGhostPins,orderedAugmentedGhostCollapse,
    orderedAugmentedGhostQuotientIso,orderedWireCollapse] <;> rfl

private theorem orderedAugGhostPathMap {A B G K : Type*}
    (s d : G→A) (u v : K→B) (a : G→Bool) (b : K→Bool) (p : A→B)
    (hEdge : ∀ e,a e=true→fkIntrinsicConnected u v b (p (s e)) (p (d e)))
    {x y : A} (h : fkIntrinsicConnected s d a x y) :
    fkIntrinsicConnected u v b (p x) (p y) := by
  induction h with
  | rel x y h =>
    obtain ⟨e,he,rfl,rfl⟩ := h
    exact hEdge e he
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact Relation.EqvGen.trans _ _ _ h₁ h₂

theorem orderedAugmentedGhost_wiredConnected_iff {M : ℕ}
    (s d : E→V) (l : H→V) (a : GhostExtraMeshEdge V E H M→Bool)
    (x y : GraphFKVertex (V⊕Unit) M) :
    OrderedWiredConnected (graphFKSrc (ghostFieldGraphSrc s l)) (graphFKDst (ghostFieldGraphDst d)) a
        (orderedAugmentedGhostPins V M) x y ↔
      fkIntrinsicConnected (ghostTrotterSrc s l) (ghostTrotterDst d)
        ((ghostExtraMeshBitsEquiv M).symm a).1 (orderedAugmentedGhostCollapse x) (orderedAugmentedGhostCollapse y) := by
  let S := graphFKSrc (M:=M) (ghostFieldGraphSrc s l)
  let D := graphFKDst (M:=M) (ghostFieldGraphDst (H:=H) d)
  let U := ghostTrotterSrc (n:=M) s l
  let W := ghostTrotterDst (H:=H) (n:=M) d
  let P := orderedAugmentedGhostPins V M
  let c := orderedWireCollapse P
  let p := orderedAugmentedGhostCollapse (V:=V) (M:=M)
  let j := orderedAugmentedGhostQuotientIso V M
  let e := (ghostExtraMeshEdgeEquiv V E H M).symm
  let b : GhostTrotterEdge V E H M→Bool := a∘e∘Sum.inl
  have hP : P.Nonempty := ⟨(.inr (),0),by simp [P,orderedAugmentedGhostPins]⟩
  have hc (z : GraphFKVertex (V⊕Unit) M) : j (c z)=p z :=
    orderedAugmentedGhostQuotientIso_collapse V M z
  have hinv (z : GraphFKVertex (V⊕Unit) M) : j.symm (p z)=c z := by
    rw [←hc,Equiv.symm_apply_apply]
  have hS (z : GhostTrotterEdge V E H M) : p (S (e (.inl z)))=U z := by
    rcases z with (⟨i,t⟩|⟨v,t⟩)|⟨i,t⟩ <;> rfl
  have hD (z : GhostTrotterEdge V E H M) : p (D (e (.inl z)))=W z := by
    rcases z with (⟨i,t⟩|⟨v,t⟩)|⟨i,t⟩ <;> rfl
  change OrderedWiredConnected S D a P x y ↔ fkIntrinsicConnected U W b (p x) (p y)
  rw [←orderedWireCollapse_connected_iff S D a P hP x y]
  constructor
  · intro h
    rw [←hc x,←hc y]
    apply orderedAugGhostPathMap (c∘S) (c∘D) U W a b j _ h
    intro z hz
    obtain ⟨(z|t),rfl⟩ := e.surjective z
    · change fkIntrinsicConnected U W b (j (c (S (e (.inl z))))) (j (c (D (e (.inl z)))))
      rw [hc,hc,hS,hD]
      exact Relation.EqvGen.rel _ _ ⟨z,hz,rfl,rfl⟩
    · change fkIntrinsicConnected U W b (j (c (S (e (.inr t))))) (j (c (D (e (.inr t)))))
      rw [hc,hc]
      change fkIntrinsicConnected U W b (.inr ()) (.inr ())
      exact Relation.EqvGen.refl _
  · intro h
    change fkIntrinsicConnected (c∘S) (c∘D) a (c x) (c y)
    rw [←hinv x,←hinv y]
    apply orderedAugGhostPathMap U W (c∘S) (c∘D) b a j.symm _ h
    intro z hz
    rw [←hS,←hD,hinv,hinv]
    exact Relation.EqvGen.rel _ _ ⟨e (.inl z),hz,rfl,rfl⟩

theorem orderedAugmentedGhost_hit_iff {M : ℕ}
    (s d : E→V) (l : H→V) (a : GhostExtraMeshEdge V E H M→Bool)
    (x : GraphFKVertex (V⊕Unit) M) :
    orderedFKHitsPin (graphFKSrc (ghostFieldGraphSrc s l)) (graphFKDst (ghostFieldGraphDst d)) a
        (orderedAugmentedGhostPins V M) x ↔
      fkIntrinsicConnected (ghostTrotterSrc s l) (ghostTrotterDst d)
        ((ghostExtraMeshBitsEquiv M).symm a).1 (orderedAugmentedGhostCollapse x) (.inr ()) := by
  let y : GraphFKVertex (V⊕Unit) M := (.inr (),0)
  have hy : y∈orderedAugmentedGhostPins V M := by simp [y,orderedAugmentedGhostPins]
  exact (orderedFKHitsPin_iff_wired_anchor _ _ _ _ x y hy).trans
    (orderedAugmentedGhost_wiredConnected_iff s d l a x y)

end TFIMCKG
