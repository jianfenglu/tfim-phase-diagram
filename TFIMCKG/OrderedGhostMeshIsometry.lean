module
public import TFIMCKG.OrderedGhostStripExterior

/-! Transport actual conditional ghost probabilities and intrinsic masked
events through literal graph isomorphisms, allowing independent orientation
changes of undirected bonds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

section Iso
variable {V W E F : Type*}

def orderedIncidenceIso (ev : V ≃ W) (ee : E ≃ F)
    (s d : E → V) (u v : F → W) : Prop :=
  ∀ e, (ev (s e) = u (ee e) ∧ ev (d e) = v (ee e)) ∨
    (ev (s e) = v (ee e) ∧ ev (d e) = u (ee e))

theorem orderedIncidenceIso_symm {ev : V ≃ W} {ee : E ≃ F}
    {s d : E → V} {u v : F → W} (h : orderedIncidenceIso ev ee s d u v) :
    orderedIncidenceIso ev.symm ee.symm u v s d := by
  intro e
  rcases h (ee.symm e) with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact .inl ⟨by simpa using (congrArg ev.symm h1).symm, by simpa using (congrArg ev.symm h2).symm⟩
  · exact .inr ⟨by simpa using (congrArg ev.symm h2).symm, by simpa using (congrArg ev.symm h1).symm⟩

private theorem orderedConnection_map {ev : V ≃ W} {ee : E ≃ F}
    {s d : E → V} {u v : F → W} (he : orderedIncidenceIso ev ee s d u v)
    (ω : E → Bool) (η : F → Bool) (hω : ∀ e, ω e = η (ee e)) {x y : V}
    (hc : fkIntrinsicConnected s d ω x y) :
    fkIntrinsicConnected u v η (ev x) (ev y) := by
  induction hc with
  | refl => exact Relation.EqvGen.refl _
  | rel a b h =>
    obtain ⟨e,hopen,rfl,rfl⟩ := h
    rcases he e with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact Relation.EqvGen.rel _ _ ⟨ee e,(hω e).symm.trans hopen,hs.symm,hd.symm⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨ee e,(hω e).symm.trans hopen,hd.symm,hs.symm⟩)
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem orderedConnection_iso {ev : V ≃ W} {ee : E ≃ F}
    {s d : E → V} {u v : F → W} (he : orderedIncidenceIso ev ee s d u v)
    (ω : E → Bool) (η : F → Bool) (hω : ∀ e, ω e = η (ee e)) (x y : V) :
    fkIntrinsicConnected s d ω x y ↔ fkIntrinsicConnected u v η (ev x) (ev y) := by
  refine ⟨orderedConnection_map he ω η hω, ?_⟩
  intro h
  have h' := orderedConnection_map (orderedIncidenceIso_symm he) η ω
    (fun e => by simpa using (hω (ee.symm e)).symm) h
  simpa using h'

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

theorem orderedFKBondMarginal_iso {ev : V ≃ W} {ee : E ≃ F}
    {s d : E → V} {u v : F → W} (he : orderedIncidenceIso ev ee s d u v)
    (J : E → ℝ) (K : F → ℝ) (hJ : ∀ e, J e = K (ee e))
    (ω : E → Bool) (η : F → Bool) (hω : ∀ e, ω e = η (ee e)) :
    fkFreeBondMarginal s d J ω = fkFreeBondMarginal u v K η := by
  have hW : fkBondWeight J ω = fkBondWeight K η := by
    apply Fintype.prod_equiv ee
    intro e
    rw [hJ e,hω e]
  unfold fkFreeBondMarginal
  let κ := Equiv.arrowCongr ev (Equiv.refl Bool)
  have hκ (a : V → Bool) (x : V) : κ a (ev x) = a x := by simp [κ]
  apply Fintype.sum_equiv κ
  intro a
  have hC : fkColorCompatible s d ω a ↔ fkColorCompatible u v η (κ a) := by
    constructor
    · intro h e ho
      obtain ⟨b,rfl⟩ := ee.surjective e
      have hb := h b ((hω b).trans ho)
      rcases he b with ⟨hs,hd⟩|⟨hs,hd⟩
      · rw [←hs,←hd,hκ,hκ]
        exact hb
      · rw [←hd,←hs,hκ,hκ]
        exact hb.symm
    · intro h e ho
      have hb := h (ee e) ((hω e).symm.trans ho)
      rcases he e with ⟨hs,hd⟩|⟨hs,hd⟩
      · rwa [←hs,←hd,hκ,hκ] at hb
      · rw [←hd,←hs,hκ,hκ] at hb
        exact hb.symm
  rw [fkJointWeight,hC,hW]
  rfl

end Iso

section Ghost
variable {V W E F G H : Type*}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype G] [Fintype H]

theorem fkGhostConditionalConnection_comm (s d : E → V) (u v : G → V)
    (J : E → ℝ) (B : G → ℝ) (P : (E → Bool) → Prop) (t : ℝ) (x y : V) :
    fkGhostConditionalConnection s d u v J B P t x y =
      fkGhostConditionalConnection s d u v J B P t y x := by
  unfold fkGhostConditionalConnection
  dsimp only
  apply congrArg (· / (∑ a, if P (a ∘ Sum.inl) then
    fkFreeBondMarginal (Sum.elim s u) (Sum.elim d v) (fkAddGhostCoupling J B t) a else 0))
  apply Finset.sum_congr rfl
  intro a _
  have hc : fkIntrinsicConnected (Sum.elim s u) (Sum.elim d v) a x y ↔
      fkIntrinsicConnected (Sum.elim s u) (Sum.elim d v) a y x :=
    ⟨Relation.EqvGen.symm _ _,Relation.EqvGen.symm _ _⟩
  rw [hc]

theorem fkGhostConditionalConnection_iso
    (ev : V ≃ W) (ee : E ≃ F) (eg : G ≃ H)
    (s d : E → V) (u v : G → V) (J : E → ℝ) (B : G → ℝ) (P : (E → Bool) → Prop)
    (s' d' : F → W) (u' v' : H → W) (J' : F → ℝ) (B' : H → ℝ) (P' : (F → Bool) → Prop)
    (hE : orderedIncidenceIso ev ee s d s' d') (hG : orderedIncidenceIso ev eg u v u' v')
    (hJ : ∀ e, J e = J' (ee e)) (hB : ∀ e, B e = B' (eg e))
    (hP : ∀ z, P (z ∘ ee) ↔ P' z) (t : ℝ) (x y : V) :
    fkGhostConditionalConnection s d u v J B P t x y =
      fkGhostConditionalConnection s' d' u' v' J' B' P' t (ev x) (ev y) := by
  let f := Equiv.sumCongr ee eg
  let A := Equiv.arrowCongr f (Equiv.refl Bool)
  have hA (a : E ⊕ G → Bool) (e : E ⊕ G) : a e = A a (f e) := by simp [A]
  have hF : orderedIncidenceIso ev f (Sum.elim s u) (Sum.elim d v) (Sum.elim s' u') (Sum.elim d' v') := by
    intro e
    cases e with
    | inl e => exact hE e
    | inr e => exact hG e
  have hK (e) : fkAddGhostCoupling J B t e = fkAddGhostCoupling J' B' t (f e) := by
    cases e with
    | inl e => exact hJ e
    | inr e => exact congrArg (t * ·) (hB e)
  have hh (a : E ⊕ G → Bool) : P (a ∘ Sum.inl) ↔ P' (A a ∘ Sum.inl) := by
    have ha : a ∘ Sum.inl = (A a ∘ Sum.inl) ∘ ee := funext fun e => hA a (.inl e)
    rw [ha,hP]
  unfold fkGhostConditionalConnection
  apply congrArg₂ (· / ·)
  · apply Fintype.sum_equiv A
    intro a
    rw [hh a,orderedConnection_iso hF a (A a) (hA a),orderedFKBondMarginal_iso hF _ _ hK a (A a) (hA a)]
  · apply Fintype.sum_equiv A
    intro a
    rw [hh a,orderedFKBondMarginal_iso hF _ _ hK a (A a) (hA a)]

end Ghost
end TFIMCKG
