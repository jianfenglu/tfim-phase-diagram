module
public import TFIMCKG.OrderedAnnulusEmbeddedRate
public import TFIMCKG.OrderedAnnulusNestedExposure

/-! Generic normalization of the raw mass stopping inequality.
Factors and profile expectations are normalized by the same
fixed ambient Gibbs partition function. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical BigOperators
variable {V E : Type*} [Fintype V] [Fintype E]

theorem orderedFKEventMass_eq_weighted_mulZ (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0≤J e)
    (P : (E → Bool) → Prop) :
    orderedFKEventMass s d J P = (orderedFKWeightedEvent (fkFreeBondMarginal s d J) P)*fkFreePartition s d J := by
  unfold orderedFKWeightedEvent orderedFKEventMass fkFreePartition
  rw [div_mul_cancel₀]
  exact (fkFreePartition_pos s d J hJ).ne'

theorem orderedAnnulus_normalize_stopping
    (s d : E → V) (J : E → ℝ) (hJ : ∀ e, 0≤J e) (F : (E → Bool) → Prop)
    (Q : ℕ → (E → Bool) → Prop) (g : (E → Bool) → ℝ) (L : ℝ) (N : ℕ)
    (h : orderedFKEventMass s d J F ≤ (∑ i ∈ Finset.range N,orderedFKEventMass s d J (Q i)) +
      L*(∑ a, fkFreeBondMarginal s d J a*g a)) :
    fkFreeAverage s d J (fun a => if F a then 1 else 0) ≤
      (∑ i ∈ Finset.range N, fkFreeAverage s d J (fun a => if Q i a then 1 else 0)) +
        L*fkFreeAverage s d J g := by
  let Z := fkFreePartition s d J
  have hZ : 0 < Z := fkFreePartition_pos s d J hJ
  simp_rw [orderedFKEventMass_eq_weighted_mulZ s d J hJ,orderedFKWeightedEvent_eq_average] at h
  rw [← Finset.sum_mul] at h
  apply (mul_le_mul_iff_of_pos_right hZ).mp
  rw [add_mul,mul_assoc]
  have hC : fkFreeAverage s d J g * Z = ∑ a, fkFreeBondMarginal s d J a*g a := by
    unfold fkFreeAverage
    rw [div_mul_cancel₀ _ hZ.ne']
  rw [hC]
  exact h

end TFIMCKG
