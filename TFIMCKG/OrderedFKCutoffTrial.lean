module
public import TFIMCKG.OrderedFKLocalRelabel
public import TFIMCKG.OrderedAnnulusEmbeddedRate

/-! Turning a cutoff-free graph estimate into an adapted uniform
trial for the uncut graph. The excluded variables have exactly zero
strength in the comparator, not an unverified boundary law. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {E G V : Type*} [Fintype E] [Fintype G] [Fintype V]

def orderedFKZeroExterior (J : E ⊕ G → ℝ) : E ⊕ G → ℝ :=
  Sum.elim (J ∘ Sum.inl) (fun _ => 0)

private theorem orderedFKZeroExterior_closed (s d : E ⊕ G → V) (J : E ⊕ G → ℝ)
    (a : E → Bool) :
    fkBoundarySliceWeight s d (orderedFKZeroExterior J) (a,fun _ => false) =
      fkFreeBondMarginal (s ∘ Sum.inl) (d ∘ Sum.inl) (J ∘ Sum.inl) a := by
  have hW : fkBondWeight (orderedFKZeroExterior J) (Sum.elim a (fun _ => false)) =
      fkBondWeight (J ∘ Sum.inl) a := by
    unfold fkBondWeight
    rw [Fintype.prod_sum_type]
    simp [orderedFKZeroExterior,Function.comp_def]
  unfold fkBoundarySliceWeight fkFreeBondMarginal
  apply Finset.sum_congr rfl
  intro z _
  have hC : fkColorCompatible s d (Sum.elim a (fun _ => false)) z ↔
      fkColorCompatible (s ∘ Sum.inl) (d ∘ Sum.inl) a z := by
    constructor
    · intro h e he
      exact h (.inl e) he
    · intro h e he
      cases e with
      | inl e => exact h e he
      | inr e => simp at he
  unfold fkJointWeight
  rw [propext hC,hW]

private theorem orderedFKZeroExterior_open_zero (s d : E ⊕ G → V) (J : E ⊕ G → ℝ)
    (a : E → Bool) (b : G → Bool) (hb : b ≠ fun _ => false) :
    fkBoundarySliceWeight s d (orderedFKZeroExterior J) (a,b) = 0 := by
  have hEx : ∃ e, b e = true := by
    by_contra hn
    push_neg at hn
    exact hb (funext (fun e => Bool.eq_false_of_not_eq_true (hn e)))
  obtain ⟨e,he⟩ := hEx
  have hw : fkBondWeight (orderedFKZeroExterior J) (Sum.elim a b) = 0 := by
    unfold fkBondWeight
    apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr e))
    simp [orderedFKZeroExterior,he]
  unfold fkBoundarySliceWeight fkFreeBondMarginal
  simp [fkJointWeight,hw]

theorem orderedFKZeroExterior_mass (s d : E ⊕ G → V) (J : E ⊕ G → ℝ)
    (P : (E → Bool) → Prop) :
    orderedFKEventMass s d (orderedFKZeroExterior J) (fun a => P (fun e => a (.inl e))) =
      orderedFKEventMass (s ∘ Sum.inl) (d ∘ Sum.inl) (J ∘ Sum.inl) P := by
  let A (a : E ⊕ G → Bool) := P (fun e => a (.inl e))
  let prof (a : E ⊕ G → Bool) := fun f : G => a (.inr f)
  change orderedFKEventMass s d (orderedFKZeroExterior J) A = _
  rw [orderedFKEventMass_profile_sum s d (orderedFKZeroExterior J) prof A]
  have h (b : G → Bool) :
      (fun a => A a ∧ prof a = b) = (fun a => orderedFKMatchesOutside b a ∧ P (fun e => a (.inl e))) := by
    funext a
    exact propext and_comm
  simp_rw [h,orderedFKExteriorEvent_eq_mass]
  rw [Finset.sum_eq_single (fun _ => false)]
  · unfold orderedFKEventMass
    simp only [orderedFKZeroExterior_closed]
  · intro b _ hb
    simp [orderedFKZeroExterior_open_zero s d J _ b hb]
  · simp

private theorem orderedFKWeightedEvent_as_mass {F : Type*} [Fintype F]
    (s d : F → V) (J : F → ℝ) (P : (F → Bool) → Prop) :
    orderedFKWeightedEvent (fkFreeBondMarginal s d J) P =
      orderedFKEventMass s d J P / orderedFKEventMass s d J (fun _ => True) := by
  unfold orderedFKWeightedEvent orderedFKEventMass
  simp only [ite_true]

theorem orderedFKZeroExterior_weighted (s d : E ⊕ G → V) (J : E ⊕ G → ℝ)
    (P : (E → Bool) → Prop) :
    orderedFKWeightedEvent (fkFreeBondMarginal s d (orderedFKZeroExterior J))
      (fun a => P (fun e => a (.inl e))) =
    orderedFKWeightedEvent (fkFreeBondMarginal (s ∘ Sum.inl) (d ∘ Sum.inl) (J ∘ Sum.inl)) P := by
  rw [orderedFKWeightedEvent_as_mass,orderedFKWeightedEvent_as_mass,
    orderedFKZeroExterior_mass]
  have h := orderedFKZeroExterior_mass s d J (fun _ => True)
  simpa only [h]

theorem orderedFKUniformTrial_of_cutoff_free
    (s d : E ⊕ G → V) (J : E ⊕ G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (P : (E → Bool) → Prop) (hp : ∀ ⦃v w⦄, v ≤ w → P v → P w)
    (r : ℝ) (hR : r ≤ orderedFKWeightedEvent (fkFreeBondMarginal s d (orderedFKZeroExterior J))
      (fun a => P (fun e => a (.inl e)))) :
    orderedFKUniformTrial s d J (orderedFKLeftSupport E G) (fun a => P (fun e => a (.inl e))) r := by
  rw [orderedFKZeroExterior_weighted] at hR
  apply orderedFKUniformTrial_of_positive_slices s d J hJ P r
  intro b hb
  have H := orderedFKExteriorSlice_embedded_ge (Function.Embedding.refl V) (Function.Embedding.refl E)
    (s ∘ Sum.inl) (d ∘ Sum.inl) s d (J ∘ Sum.inl) J hJ
    (fun e => Or.inl ⟨rfl,rfl⟩) (fun _ => rfl) b hb P hp
  exact hR.trans H

end TFIMCKG
