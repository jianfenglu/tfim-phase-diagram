module

public import TFIMCKG.OrderedBoundarySandwich
public import TFIMCKG.OrderedFKContraction

/-! Domain Markov property of the exact finite FK law: only the exterior
open-component wiring matters. The explicitly identified quotient is not
used when testing intrinsic crossing events. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Classical

section Wiring
variable {V E G : Type*}

abbrev FKBoundaryWiredVertex (s d : E ⊕ G → V) (b : G → Bool) :=
  Quotient (fkClusterSetoid (s ∘ Sum.inr) (d ∘ Sum.inr) b)

def fkBoundaryWiredSite (s d : E ⊕ G → V) (b : G → Bool) (x : V) :
    FKBoundaryWiredVertex s d b := Quotient.mk _ x

def fkBoundaryWiredSrc (s d : E ⊕ G → V) (b : G → Bool) (e : E) :
    FKBoundaryWiredVertex s d b := fkBoundaryWiredSite s d b (s (.inl e))

def fkBoundaryWiredDst (s d : E ⊕ G → V) (b : G → Bool) (e : E) :
    FKBoundaryWiredVertex s d b := fkBoundaryWiredSite s d b (d (.inl e))

private theorem fkExteriorPath_intoFull (s d : E ⊕ G → V) (a : E → Bool) (b : G → Bool)
    {x y : V} (hc : fkIntrinsicConnected (s ∘ Sum.inr) (d ∘ Sum.inr) b x y) :
    fkIntrinsicConnected s d (Sum.elim a b) x y := by
  induction hc with
  | rel x y h =>
    obtain ⟨e,he,hx,hy⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨.inr e,he,hx,hy⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem fkBoundaryProjection_surjective (s d : E ⊕ G → V) (b : G → Bool) :
    Function.Surjective (fkBoundaryWiredSite s d b) := Quotient.mk_surjective

private theorem fkBoundaryProjection_fiber (s d : E ⊕ G → V) (a : E → Bool) (b : G → Bool)
    (x y : V) (h : fkBoundaryWiredSite s d b x = fkBoundaryWiredSite s d b y) :
    fkIntrinsicConnected s d (Sum.elim a b) x y :=
  fkExteriorPath_intoFull s d a b (Quotient.exact h)

private theorem fkBoundaryProjection_edge (s d : E ⊕ G → V) (a : E → Bool) (b : G → Bool)
    (e : E ⊕ G) (he : Sum.elim a b e = true) :
    fkIntrinsicConnected (fkBoundaryWiredSrc s d b) (fkBoundaryWiredDst s d b) a
      (fkBoundaryWiredSite s d b (s e)) (fkBoundaryWiredSite s d b (d e)) := by
  rcases e with e|e
  · exact Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩
  · have hq : fkBoundaryWiredSite s d b (s (.inr e)) = fkBoundaryWiredSite s d b (d (.inr e)) := by
      apply Quotient.sound
      exact Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩
    rw [hq]
    exact Relation.EqvGen.refl _

/-- Exact boundary wiring obtained from the frozen physical exterior
configuration, not a fictitious conditional independence assumption. -/
theorem fkBoundaryWiredConnected_iff (s d : E ⊕ G → V) (a : E → Bool) (b : G → Bool) {x y : V} :
    fkIntrinsicConnected s d (Sum.elim a b) x y ↔
      fkIntrinsicConnected (fkBoundaryWiredSrc s d b) (fkBoundaryWiredDst s d b) a
        (fkBoundaryWiredSite s d b x) (fkBoundaryWiredSite s d b y) :=
  fkIntrinsicConnected_contract_iff s d _ _ _ _ _ (fkBoundaryProjection_surjective s d b)
    (fkBoundaryProjection_fiber s d a b) (fkBoundaryProjection_edge s d a b)
    (fun e he => ⟨.inl e,he,rfl,rfl⟩)

theorem fkBoundaryWiredClusterCount (s d : E ⊕ G → V) (a : E → Bool) (b : G → Bool) :
    Nat.card (Quotient (fkClusterSetoid s d (Sum.elim a b))) =
    Nat.card (Quotient (fkClusterSetoid (fkBoundaryWiredSrc s d b) (fkBoundaryWiredDst s d b) a)) :=
  fkClusterCount_contract s d _ _ _ _ _
    (fkBoundaryProjection_surjective s d b) (fkBoundaryProjection_fiber s d a b)
    (fkBoundaryProjection_edge s d a b) (fun e he => ⟨.inl e,he,rfl,rfl⟩)

end Wiring

section ExactLaw
variable {V E G : Type*} [Fintype V] [Fintype E] [Fintype G]

noncomputable instance fkBoundaryWiredFintype (s d : E ⊕ G → V) (b : G → Bool) :
    Fintype (FKBoundaryWiredVertex s d b) := Fintype.ofFinite _

/-- Exact joint weight decomposition: the exterior contributes a common
product prefactor, and the interior is the wired FK law. -/
theorem fkBoundarySliceWeight_eq_wired (s d : E ⊕ G → V) (J : E ⊕ G → ℝ)
    (a : E → Bool) (b : G → Bool) :
    fkBoundarySliceWeight s d J (a,b) =
      fkBondWeight (J ∘ Sum.inr) b *
        fkFreeBondMarginal (fkBoundaryWiredSrc s d b) (fkBoundaryWiredDst s d b) (J ∘ Sum.inl) a := by
  simp only [fkBoundarySliceWeight,fkFreeBondMarginal,fkFreeBondWeight_eq_two_pow_clusters]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  rw [fkBoundaryWiredClusterCount s d a b]
  have h : fkBondWeight J (Sum.elim a b) =
      fkBondWeight (J ∘ Sum.inl) a * fkBondWeight (J ∘ Sum.inr) b := by
    unfold fkBondWeight
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
    congr 1
  rw [h]
  ring

/-- Domain Markov property for normalized two-point connectivity. All
boundary identifications are exactly those created by the physical
configuration outside, and all conditional normalizations agree. -/
theorem fkBoundarySliceMean_eq_wired (s d : E ⊕ G → V) (J : E ⊕ G → ℝ)
    (b : G → Bool) (hb : 0 < finiteSlicePartition (fkBoundarySliceWeight s d J) b)
    (x y : V) :
    let F := fun a : (E → Bool) × (G → Bool) =>
      if fkIntrinsicConnected s d (Sum.elim a.1 a.2) x y then (1:ℝ) else 0
    finiteSliceMean (fkBoundarySliceWeight s d J) F b =
      fkFreeAverage (fkBoundaryWiredSrc s d b) (fkBoundaryWiredDst s d b) (J ∘ Sum.inl)
        (fun a => if fkIntrinsicConnected (fkBoundaryWiredSrc s d b) (fkBoundaryWiredDst s d b) a
          (fkBoundaryWiredSite s d b x) (fkBoundaryWiredSite s d b y) then 1 else 0) := by
  dsimp only
  unfold finiteSliceMean finiteSlicePartition fkFreeAverage fkFreePartition
  simp_rw [fkBoundarySliceWeight_eq_wired, fkBoundaryWiredConnected_iff, mul_assoc]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  apply mul_div_mul_left
  intro h0
  have hz : finiteSlicePartition (fkBoundarySliceWeight s d J) b = 0 := by
    unfold finiteSlicePartition
    simp_rw [fkBoundarySliceWeight_eq_wired,h0,zero_mul,Finset.sum_const_zero]
  linarith

end ExactLaw
end TFIMCKG
