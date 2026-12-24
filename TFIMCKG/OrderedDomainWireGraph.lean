module
public import TFIMCKG.OrderedDomainWireFactor

/-! The local slice uses the abstract exterior relation only
through its finite realized anchor pairs. This preserves the
intrinsic graph when evaluating the test event. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {X V E G : Type*}

abbrev OrderedExteriorWirePair (S : Setoid X) (i : V → X) :=
  {e : V×V // S.r (i e.1) (i e.2)}

def orderedExteriorWireSrc (S : Setoid X) (i : V → X) : OrderedExteriorWirePair S i → V :=
  fun e => e.val.1

def orderedExteriorWireDst (S : Setoid X) (i : V → X) : OrderedExteriorWirePair S i → V :=
  fun e => e.val.2

theorem ordered_domain_wire_after_eq
    (S : Setoid X) (i : V → X) (s d : E → V) (a : E → Bool) :
    orderedAnchorAfter (fun u v => decide (S.r (i u) (i v)))
      (fun e : {e : E // a e=true} => s e.1) (fun e : {e : E // a e=true} => d e.1) =
    fkClusterSetoid (Sum.elim s (orderedExteriorWireSrc S i))
      (Sum.elim d (orderedExteriorWireDst S i)) (Sum.elim a (fun _ => true)) := by
  ext x y
  change Relation.EqvGen (fun u v => decide (S.r (i u) (i v))=true ∨
    orderedWirePair (fun e : {e : E // a e=true} => s e.1)
      (fun e : {e : E // a e=true} => d e.1) u v) x y ↔
    fkIntrinsicConnected (Sum.elim s (orderedExteriorWireSrc S i))
      (Sum.elim d (orderedExteriorWireDst S i)) (Sum.elim a (fun _ => true)) x y
  constructor
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    | rel u v h =>
      rcases h with h|⟨e,hs,hd⟩
      · exact Relation.EqvGen.rel _ _ ⟨.inr ⟨(u,v),of_decide_eq_true h⟩,rfl,rfl,rfl⟩
      · exact Relation.EqvGen.rel _ _ ⟨.inl e.val,e.property,hs,hd⟩
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    | rel u v h =>
      obtain ⟨e,he,hs,hd⟩ := h
      rcases e with e|e
      · exact Relation.EqvGen.rel _ _ (.inr ⟨⟨e,he⟩,hs,hd⟩)
      · change orderedExteriorWireSrc S i e=u at hs
        change orderedExteriorWireDst S i e=v at hd
        rw [← hs,← hd]
        exact Relation.EqvGen.rel _ _ (.inl (decide_eq_true e.property))

/-- Reindexing the ambient edge split: the exterior bits are fixed,
and only the realized open inner edges add generators. -/
theorem ordered_domain_ambient_wire_eq (i : V → X) (s d : E → V)
    (sₑ dₑ : G → X) (a : E → Bool) (b : G → Bool) :
    fkClusterSetoid (Sum.elim (i∘s) sₑ) (Sum.elim (i∘d) dₑ) (Sum.elim a b) =
    orderedWireFull (fkClusterSetoid sₑ dₑ b) i
      (fun e : {e : E // a e=true} => s e.1) (fun e : {e : E // a e=true} => d e.1) := by
  ext x y
  let S := fkClusterSetoid sₑ dₑ b
  change fkIntrinsicConnected (Sum.elim (i∘s) sₑ) (Sum.elim (i∘d) dₑ) (Sum.elim a b) x y ↔
    Relation.EqvGen (fun u v => S.r u v ∨ ∃ e : {e : E // a e=true}, i (s e.val)=u ∧ i (d e.val)=v) x y
  constructor
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    | rel u v h =>
      obtain ⟨e,he,hs,hd⟩ := h
      rcases e with e|e
      · exact Relation.EqvGen.rel _ _ (.inr ⟨⟨e,he⟩,hs,hd⟩)
      · exact Relation.EqvGen.rel _ _ (.inl (Relation.EqvGen.rel _ _ ⟨e,he,hs,hd⟩))
  · intro h
    have hExterior {u v : X} (hh : S.r u v) :
        fkIntrinsicConnected (Sum.elim (i∘s) sₑ) (Sum.elim (i∘d) dₑ) (Sum.elim a b) u v := by
      induction hh with
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
      | rel u v hh =>
        obtain ⟨e,he,hs,hd⟩ := hh
        exact Relation.EqvGen.rel _ _ ⟨.inr e,he,hs,hd⟩
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    | rel u v h =>
      rcases h with h|⟨e,hs,hd⟩
      · exact hExterior h
      · exact Relation.EqvGen.rel _ _ ⟨.inl e.val,e.property,hs,hd⟩

end TFIMCKG
