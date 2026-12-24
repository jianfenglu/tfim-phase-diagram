module

public import TFIMCKG.NewResults.Lift.Contacts

/-!
# Condition on the first graph before choosing contacts

Appendix J.10, pp. 144–145, L5488–5504. The donor contains an
independent parity graph and the full reserve. No conditioning on
the support or the realized second graph enters the choice of a pair.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

/-- A fixed pair is separated if some compatible labeling differs there. -/
def sheetSplit (p U : E → Bool) (u v : V) : Prop :=
  ∃ x, fkTwistCompatible s d p U x ∧ x u ≠ x v

/-- Probability of a test of the donor support, before conditioning. -/
def donorMass (A : (E → Bool) → Prop) :=
  (∑ R, cycleMass s d J R *
      ∑ ω, reserveWeight J ω * (if A (R ⊔ ω) then 1 else 0)) /
    ∑ R, cycleMass s d J R

variable {J} {p q P : E → Bool}

theorem donorMass_nonneg (hJ : 0 ≤ J) (A) : 0 ≤ donorMass s d J A := by
  have h (R) := cycleMass_nonneg s d J hJ R
  exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (h _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (reserveWeight_nonneg _ _)
      (ite_nonneg zero_le_one le_rfl))) (Finset.sum_nonneg fun _ _ => h _)

theorem donorMass_union (hJ : 0 ≤ J) {A B C : (E → Bool) → Prop}
    (h : ∀ U, A U → B U ∨ C U) :
    donorMass s d J A ≤ donorMass s d J B + donorMass s d J C := by
  unfold donorMass
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => cycleMass_nonneg s d J hJ _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun R _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) (cycleMass_nonneg s d J hJ R)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (reserveWeight_nonneg _ _)
  specialize h (R ⊔ ω)
  split_ifs <;> norm_num
  all_goals tauto

theorem donorMass_two_contacts (hJ : 0 ≤ J) {ε : ℝ}
    (u v : Bool → V)
    (h : ∀ y, fkTwistCompatible s d p P y → ∃ b, y (u b) ≠ y (v b))
    (hm : ∀ b, donorMass s d J (fun U => sheetSplit s d p (P ⊔ U) (u b) (v b)) ≤ ε) :
    donorMass s d J (fun U => allocatedException s d p q P (P ⊔ U)) ≤ 2*ε := by
  rw [two_mul]
  refine le_trans (donorMass_union s d hJ ?_) (add_le_add (hm false) (hm true))
  rintro U ⟨⟨x,hx⟩,_⟩
  have hp : fkTwistCompatible s d p P x :=
    fun e he => hx e (Bool.le_iff_imp.mp ((show P ≤ P ⊔ U from le_sup_left) e) he)
  obtain ⟨b,hb⟩ := h x hp
  cases b
  · exact Or.inl ⟨x,hx,hb⟩
  · exact Or.inr ⟨x,hx,hb⟩

variable [Fintype V] [DecidableEq V]

/-- Taking the average over the first graph restores the original measure.
The donor bound need only hold for even first graphs of the target class. -/
theorem pooledMean_le_donorMass (hJ : 0 ≤ J) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ P, binaryIncidence s d (binaryBit ∘ P) = 0 → liftException s d p q P P →
      donorMass s d J (fun U => allocatedException s d p q P (P ⊔ U)) ≤ ε) :
    pooledMean s d J (fun Q U => if liftException s d p q Q U then 1 else 0) ≤ 4*ε := by
  have hp := sum_cycleMass_pos s d J
  refine le_trans (pooledMean_select s d p q hJ) ((div_le_iff₀ (pow_pos hp _)).mpr ?_)
  rw [mul_assoc (4:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sq,← mul_assoc,mul_comm _ (∑ P, cycleMass s d J P),Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  by_cases he : liftException s d p q P P
  · by_cases hp' : binaryIncidence s d (binaryBit ∘ P) = 0
    · have ht := (div_le_iff₀ hp).mp (h P hp' he)
      simp only [mul_assoc,← Finset.mul_sum,sup_assoc]
      exact mul_le_mul_of_nonneg_left ht (cycleMass_nonneg s d J hJ _)
    · simp [cycleMass,hp']
  · simp only [allocatedException,he,and_false,↓reduceIte,mul_zero,Finset.sum_const_zero]
    exact mul_nonneg (cycleMass_nonneg s d J hJ _) (mul_nonneg hε hp.le)

end TFIMCKG
