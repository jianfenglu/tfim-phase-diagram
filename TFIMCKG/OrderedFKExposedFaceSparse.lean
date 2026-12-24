module
public import TFIMCKG.OrderedFKConditionalBatch

/-! The sparse-contact estimate in the exposed-face argument:
closing all bonds incident to a deterministic small set costs only its
total coupling, and two decreasing events multiply by FK association. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators

variable {V E X : Type*} [Fintype V] [Fintype E]

theorem orderedFKEventMass_decreasing_assoc (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (A B : (E → Bool) → Prop)
    (hA : ∀ ⦃w v⦄, w ≤ v → A v → A w)
    (hB : ∀ ⦃w v⦄, w ≤ v → B v → B w) :
    orderedFKEventMass s d J A * orderedFKEventMass s d J B ≤
      fkFreePartition s d J * orderedFKEventMass s d J (fun w => A w ∧ B w) := by
  classical
  let f (w : E → Bool) : ℝ := if A w then 0 else 1
  let g (w : E → Bool) : ℝ := if B w then 0 else 1
  have hF (w) : 0 ≤ f w := by unfold f; split <;> norm_num
  have hG (w) : 0 ≤ g w := by unfold g; split <;> norm_num
  have hf : Monotone f := by
    intro w v h
    by_cases hw : A w
    · simpa only [f,hw,ite_true] using hF v
    · have hv : ¬A v := fun ha => hw (hA h ha)
      simp [f,hw,hv]
  have hg : Monotone g := by
    intro w v h
    by_cases hw : B w
    · simpa only [g,hw,ite_true] using hG v
    · have hv : ¬B v := fun hb => hw (hB h hb)
      simp [g,hw,hv]
  have hsum (P : (E → Bool) → Prop) :
      (∑ w, fkFreeBondMarginal s d J w * (if P w then (0:ℝ) else 1)) =
        fkFreePartition s d J - orderedFKEventMass s d J P := by
    unfold fkFreePartition orderedFKEventMass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : P w <;> simp [h]
  have hboth :
      (∑ w, fkFreeBondMarginal s d J w * (f w * g w)) =
        fkFreePartition s d J - orderedFKEventMass s d J A -
          orderedFKEventMass s d J B + orderedFKEventMass s d J (fun w => A w ∧ B w) := by
    unfold fkFreePartition orderedFKEventMass
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases ha : A w <;> by_cases hb : B w <;> simp [f,g,ha,hb]
  have h := fkFreeBondMarginal_fkg s d J hJ f g hF hG hf hg
  change (_ * _) ≤ fkFreePartition s d J * _ at h
  rw [hboth] at h
  change (∑ w, fkFreeBondMarginal s d J w * (if A w then 0 else 1)) *
    (∑ w, fkFreeBondMarginal s d J w * (if B w then 0 else 1)) ≤ _ at h
  rw [hsum,hsum] at h
  linarith only [h]

/-- Literal finite FK version of the bridge-deletion step: if all
contacts are in a prescribed set and closing the indicated bonds kills
all contacts, the cost only depends on the total coupling closed. -/
theorem orderedFKEventMass_sparseContact (s d : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (contacts : (E → Bool) → Finset X)
    (hContacts : ∀ ⦃w v⦄, w ≤ v → contacts w ⊆ contacts v)
    (S : Finset X) (D : Finset E)
    (hKill : ∀ w, contacts w ⊆ S → orderedFKAllValue D false w → contacts w = ∅) :
    Real.exp (-2 * ∑ e ∈ D,J e) *
      orderedFKEventMass s d J (fun w => contacts w ⊆ S) ≤
        orderedFKEventMass s d J (fun w => contacts w = ∅) := by
  classical
  let Z := fkFreePartition s d J
  have hZ : 0 < Z := fkFreePartition_pos s d J hJ
  let A := fun w => contacts w ⊆ S
  let B := fun w => orderedFKAllValue D false w
  have hA : ∀ ⦃w v⦄, w ≤ v → A v → A w := by
    intro w v h hv
    exact (hContacts h).trans hv
  have hB : ∀ ⦃w v⦄, w ≤ v → B v → B w := by
    intro w v hw h e he
    have h' := hw e
    rw [h e he] at h'
    cases h'' : w e
    · rfl
    · rw [h''] at h'
      exact ((by decide : ¬((true : Bool) ≤ false)) h').elim
  have hadd := orderedFKEventMass_decreasing_assoc s d J hJ A B hA hB
  have hmul := (orderedFKEventMass_allClosed_bounds s d J hJ (fun _ => True) D
    (fun _ _ _ _ => Iff.rfl)).1
  change Real.exp (-2 * ∑ e ∈ D,J e) * orderedFKEventMass s d J (fun _ => True) ≤
    orderedFKEventMass s d J (fun w => True ∧ B w) at hmul
  have hT : orderedFKEventMass s d J (fun _ => True) = Z := by simp [orderedFKEventMass,Z,fkFreePartition]
  rw [hT,orderedFKEventMass_congr _ _ _ _ B (by simp)] at hmul
  have hSub := orderedFKEventMass_mono s d J hJ (P := fun w => A w ∧ B w)
    (Q := fun w => contacts w = ∅) (fun w h => hKill w h.1 h.2)
  apply le_of_mul_le_mul_left _ hZ
  calc
    _ = orderedFKEventMass s d J A * (Real.exp (-2 * ∑ e ∈ D,J e) * Z) := by ring
    _ ≤ orderedFKEventMass s d J A * orderedFKEventMass s d J B :=
      mul_le_mul_of_nonneg_left hmul (orderedFKEventMass_nonneg _ _ _ hJ _)
    _ ≤ _ := hadd.trans (mul_le_mul_of_nonneg_left hSub hZ.le)

end TFIMCKG
