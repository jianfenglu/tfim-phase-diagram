module
public import TFIMCKG.OrderedAnnulusFiniteWiringLimit

/-! Domain-Markov cluster factor on one fixed exterior. Frozen
exterior clusters that never touch the local domain contribute a
constant and cancel from the local weighted law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {X V E : Type*}

theorem ordered_domain_before_after_card_le [Finite V]
    (C : V → V → Bool) {G : Type*} (l r : G → V) :
    Nat.card (Quotient (orderedAnchorAfter C l r)) ≤
      Nat.card (Quotient (orderedAnchorBefore C)) := by
  let D := orderedAnchorBefore C
  let F := orderedAnchorAfter C l r
  have hMap (x y : V) : D.r x y → F.r x y := by
    intro h
    exact Relation.EqvGen.eqvGen_mono (fun _ _ h0 => Or.inl h0) _ _ h
  let π : Quotient D → Quotient F := Quotient.map id hMap
  have hs : Function.Surjective π := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact ⟨Quotient.mk D x,rfl⟩
  let : Fintype (Quotient D) := Fintype.ofFinite _
  let : Fintype (Quotient F) := Fintype.ofFinite _
  change Nat.card (Quotient F)≤Nat.card (Quotient D)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective π hs

/-- Augment the frozen ambient setoid by the realized open inner
bonds, as opposed to augmenting it by every candidate edge. The
denominator is independent of the inside configuration. -/
theorem ordered_domain_wire_cluster_factor [Finite X] [Finite V]
    (S : Setoid X) (i : V → X) (s d : E → V) (a : E → Bool) :
    let C := fun u v => decide (S.r (i u) (i v))
    let l := fun e : {e : E // a e=true} => s e.1
    let r := fun e : {e : E // a e=true} => d e.1
    (2:ℝ)^Nat.card (Quotient (orderedWireFull S i l r)) =
      ((2:ℝ)^Nat.card (Quotient S) / (2:ℝ)^Nat.card (Quotient (orderedAnchorBefore C))) *
        (2:ℝ)^Nat.card (Quotient (orderedAnchorAfter C l r)) := by
  intro C l r
  have hOld := orderedWire_full_count S i l r
  have hLe := ordered_domain_before_after_card_le C l r
  have hNum : Nat.card (Quotient (orderedWireFull S i l r))+
      Nat.card (Quotient (orderedAnchorBefore C)) =
      Nat.card (Quotient S)+Nat.card (Quotient (orderedAnchorAfter C l r)) := by
    change Nat.card (Quotient S) = Nat.card (Quotient (orderedWireFull S i l r))+
      (Nat.card (Quotient (orderedAnchorBefore C))-
        Nat.card (Quotient (orderedAnchorAfter C l r))) at hOld
    omega
  have hp : 0<(2:ℝ)^Nat.card (Quotient (orderedAnchorBefore C)) := by positivity
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hp.ne').mpr
  rw [← pow_add,← pow_add,hNum]

/-- Once the exterior factor is isolated, its cancellation needs no
normalization hypothesis on the local observable. -/
theorem ordered_domain_exterior_scalar_cancel {A : Type*} [Fintype A]
    (C : ℝ) (hC : 0<C) (W F : A → ℝ) :
    (∑ a,C*W a*F a)/(∑ a,C*W a)=(∑ a,W a*F a)/(∑ a,W a) := by
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,← Finset.mul_sum,mul_div_mul_left _ _ hC.ne']

end TFIMCKG
