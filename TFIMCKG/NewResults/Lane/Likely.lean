module

public import TFIMCKG.NewResults.Glue.Bound
public import TFIMCKG.OrderedFiniteContourPeierls

/-!
# Unconditional errors for a finite family of FK tests

Appendix J.8.4, L5341–5349. All events refer to the same input graph.
The error of a simultaneous test is bounded without any independence or
positive association requirement.
-/

@[expose] public noncomputable section
namespace TFIMCKG.Lane
open Finset
open scoped Classical

variable {V E : Type} [Fintype E] [Fintype V]
  (s d : E → V) (J : E → ℝ)

def Likely (A : (E → Bool) → Prop) (ε : ℝ) : Prop :=
  fkFreeAverage s d J (fun U => @ite ℝ (¬ A U) (Classical.propDecidable _) 1 0) ≤ ε

variable {s d J} {A B : (E → Bool) → Prop} {a b : ℝ}

theorem Likely.weaken (h : Likely s d J A a) (ha : a ≤ b) : Likely s d J A b :=
  le_trans h ha

theorem likely_iff (hJ : 0 ≤ J) : Likely s d J A a ↔
    orderedMeasuredEventMass (fkFreeBondMarginal s d J) (fun U => ¬ A U) ≤
      a * fkFreePartition s d J := by
  rw [Likely,fkFreeAverage,div_le_iff₀ (fkFreePartition_pos s d J hJ),orderedMeasuredEventMass]
  refine iff_of_eq (congrArg (fun z : ℝ => z ≤ a * fkFreePartition s d J) ?_)
  refine sum_congr rfl fun U _ => ?_
  by_cases ha : A U <;> simp [ha]

theorem Likely.mass (h : Likely s d J A a) (hJ : 0 ≤ J) :
    orderedMeasuredEventMass (fkFreeBondMarginal s d J) (fun U => ¬ A U) ≤
      a * fkFreePartition s d J :=
  (likely_iff hJ).mp h

theorem Likely.mono (h : Likely s d J A a) (hJ : 0 ≤ J) (hab : ∀ U, A U → B U) :
    Likely s d J B a := by
  apply (likely_iff hJ).mpr
  exact (orderedMeasuredEventMass_mono _ (fkFreeBondMarginal_nonneg s d J hJ)
    (A := fun U => ¬ B U) (fun U => mt (hab U))).trans (h.mass hJ)

theorem Likely.and (h : Likely s d J A a) (hJ : 0 ≤ J) (k : Likely s d J B b) :
    Likely s d J (fun U => A U ∧ B U) (a+b) := by
  apply (likely_iff hJ).mpr
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h.mass hJ) (k.mass hJ))
  unfold orderedMeasuredEventMass
  rw [← sum_add_distrib]
  refine sum_le_sum fun U _ => ?_
  have hU := fkFreeBondMarginal_nonneg s d J hJ U
  by_cases ha : A U <;> by_cases hb : B U <;> simp [ha,hb,hU]

theorem likely_all {I : Type} [Fintype I] (hJ : 0 ≤ J) {P : I → (E → Bool) → Prop}
    (h : ∀ i, Likely s d J (P i) a) :
    Likely s d J (fun U => ∀ i, P i U) (Fintype.card I * a) := by
  apply (likely_iff hJ).mpr
  have hμ := fkFreeBondMarginal_nonneg s d J hJ
  refine le_trans (orderedMeasuredEventMass_mono _ hμ (A := fun U => ¬ ∀ i, P i U)
    (B := fun U => ∃ i ∈ univ, ¬ P i U) (by simp)) ?_
  refine (orderedMeasuredEventMass_finset_union_le _ hμ _ (fun i U => ¬ P i U)).trans ?_
  refine (sum_le_sum (fun i _ => (h i).mass hJ)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

end TFIMCKG.Lane
