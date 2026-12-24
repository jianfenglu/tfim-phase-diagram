module
public import TFIMCKG.OrderedAnnulusAttachmentColor
public import TFIMCKG.OrderedFKExposedFaceProfiles

/-! Convert normalized arbitrary-exterior rates to unnormalized
uniform trials that compose under staged revealing. Zero-mass
slices are handled separately, without a spurious positivity premise. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

theorem orderedFKDoesNotRead_agree {E : Type*}
    (A : (E → Bool) → Prop) (S : Finset E) {a b : E → Bool}
    (hA : ∀ e ∈ S, orderedFKDoesNotRead A e)
    (hMatch : ∀ e ∉ S, a e = b e) : A a ↔ A b := by
  induction S using Finset.induction_on generalizing a with
  | empty =>
    have h : a=b := funext (fun e => hMatch e (by simp))
    rw [h]
  | insert i D hI ih =>
    let a' := Function.update a i (b i)
    have h₀ : A a' ↔ A a := hA i (Finset.mem_insert_self _ _) _ _
    apply h₀.symm.trans
    apply ih (a:=a') (fun e he => hA e (Finset.mem_insert_of_mem he))
    intro e he
    by_cases hei : e=i
    · subst e
      exact Function.update_self _ _ _
    · rw [show a' e = a e from Function.update_of_ne hei _ _]
      exact hMatch e (fun h => (Finset.mem_insert.mp h).elim hei he)

variable {E V G : Type*} [Fintype E] [Fintype V] [Fintype G]

def orderedFKLeftSupport (E G : Type*) [Fintype E] : Finset (E⊕G) :=
  Finset.univ.map ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩

theorem orderedFKUniformTrial_of_positive_slices
    (s d : E ⊕ G → V) (J : E ⊕ G → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (P : (E → Bool) → Prop) (p : ℝ)
    (hTrial : ∀ b : G → Bool,
      0 < finiteSlicePartition (fkBoundarySliceWeight s d J) b →
      p ≤ orderedFKWeightedEvent (fun a => fkBoundarySliceWeight s d J (a,b)) P) :
    orderedFKUniformTrial s d J (orderedFKLeftSupport E G)
      (fun a => P (fun e => a (.inl e))) p := by
  intro A hA
  let S := orderedFKLeftSupport E G
  let profile (a : E ⊕ G → Bool) := fun e : G => a (.inr e)
  let A₀ (b : G → Bool) := A (Sum.elim (fun _ => false) b)
  have hConst (b : G → Bool) (a : E ⊕ G → Bool) (h : profile a=b) : A a ↔ A₀ b := by
    apply orderedFKDoesNotRead_agree A S hA
    intro e he
    rcases e with e|e
    · exact (he (Finset.mem_map.mpr ⟨e,Finset.mem_univ _,rfl⟩)).elim
    · exact congrFun h e
  rw [orderedFKEventMass_profile_sum s d J profile A,Finset.mul_sum,
    orderedFKEventMass_profile_sum s d J profile (fun w => A w ∧ P (fun e => w (.inl e)))]
  apply Finset.sum_le_sum
  intro b _
  by_cases h₀ : A₀ b
  · have h1 : ∀ w, (A w ∧ profile w = b) ↔
        (orderedFKMatchesOutside b w ∧ (fun _ : E → Bool => True) (fun e => w (.inl e))) := by
      intro w
      exact ⟨fun h => ⟨h.2,trivial⟩,fun h => ⟨(hConst b w h.1).mpr h₀,h.1⟩⟩
    have h2 : ∀ w, ((A w ∧ P (fun e => w (.inl e))) ∧ profile w = b) ↔
        (orderedFKMatchesOutside b w ∧ P (fun e => w (.inl e))) := by
      intro w
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(hConst b w h.1).mpr h₀,h.2⟩,h.1⟩⟩
    have hmass0 := orderedFKExteriorEvent_eq_mass s d J b (fun _ : E → Bool => True)
    have hmassP := orderedFKExteriorEvent_eq_mass s d J b P
    rw [orderedFKEventMass_congr s d J _ _ h1,orderedFKEventMass_congr s d J _ _ h2,
      hmass0,hmassP]
    simp only [ite_true]
    let w := fun a => fkBoundarySliceWeight s d J (a,b)
    have hW (a) : 0 ≤ w a := fkFreeBondMarginal_nonneg s d J hJ _
    have hZ : 0 ≤ ∑ a,w a := Finset.sum_nonneg (fun a _ => hW a)
    change p*(∑ a,w a) ≤ ∑ a,if P a then w a else 0
    by_cases hP : 0 < ∑ a,w a
    · exact (le_div_iff₀ hP).mp (hTrial b hP)
    · rw [le_antisymm (le_of_not_gt hP) hZ,mul_zero]
      exact Finset.sum_nonneg (fun a _ => by split <;> simp [hW a])
  · have h1 : ∀ w, (A w ∧ profile w = b) ↔ False := by
      intro w
      exact ⟨fun h => h₀ ((hConst b w h.2).mp h.1),False.elim⟩
    have h2 : ∀ w, ((A w ∧ P (fun e => w (.inl e))) ∧ profile w = b) ↔ False := by
      intro w
      exact ⟨fun h => h₀ ((hConst b w h.2).mp h.1.1),False.elim⟩
    rw [orderedFKEventMass_congr s d J _ _ h1,orderedFKEventMass_congr s d J _ _ h2]
    simp [orderedFKEventMass]

end TFIMCKG
