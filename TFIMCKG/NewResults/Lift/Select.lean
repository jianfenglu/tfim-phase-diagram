module

public import TFIMCKG.NewResults.Lift.Character

/-!
# Select one parity graph of the specified global class

Appendix J.10.3, L5496–5504. At fixed aggregate parity and support,
the character sum shows directly that at least a quarter of all
allocations have the required two bits in the first parity graph.
There is no need to prescribe separately the bits on two components.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (p q : E → Bool)

def allocatedException (P U : E → Bool) : Prop :=
  (∃ x, fkTwistCompatible s d p U x) ∧ liftException s d p q P P

variable [Fintype V] [DecidableEq V]

private theorem allocation_quarter {Q U : E → Bool}
    (hQ : binaryIncidence s d (binaryBit ∘ Q) = 0) (hu : Q ≤ U)
    (ha : seamCharge Q p = 1) (hb : seamCharge Q q = 0) :
    (∑ P, allocationWeight s d U P) ≤
      4 * ∑ P, allocationWeight s d U P *
        (if seamCharge P p = 1 ∧ seamCharge P q = 0 then 1 else 0) := by
  let w := allocationWeight s d U
  let χ := fun (t P : E → Bool) => simonChar false (seamCharge P t)
  let r := fun e => p e ^^ q e
  have zero (t : E → Bool) (ht : seamCharge Q t = 1) : ∑ P, w P * χ t P = 0 := by
    have hn : ¬ ∃ c, fkTwistCompatible s d t U c := by
      rw [fkTwistCompatible_iff_cycle]
      exact fun h => one_ne_zero (ht.symm.trans (h Q hQ hu))
    exact (sum_allocationWeight_char_eq_ite s d U t).trans (ite_eq_right hn)
  have nonneg : 0 ≤ ∑ P, w P * χ q P := by
    unfold w χ
    rw [sum_allocationWeight_char_eq_ite]
    exact ite_nonneg (Finset.sum_nonneg fun _ _ => allocationWeight_nonneg _ _ _ _) le_rfl
  have he (P) : 4 * (w P * (if seamCharge P p = 1 ∧ seamCharge P q = 0 then 1 else 0)) =
      w P - w P * χ p P + w P * χ q P - w P * χ r P := by
    simp only [χ,r,seamCharge_xor]
    rcases simonBit_eq_zero_or_one (seamCharge P p) with h|h <;>
      rcases simonBit_eq_zero_or_one (seamCharge P q) with g|g <;>
      simp [h,g,simonChar,spin,show (1:ZMod 2)+1=0 by decide]
    ring
  have hz : seamCharge Q r = 1 := by rw [seamCharge_xor,ha,hb,add_zero]
  change (∑ P, w P) ≤ 4 * ∑ P, w P * (if seamCharge P p = 1 ∧ seamCharge P q = 0 then 1 else 0)
  rw [Finset.mul_sum]
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,zero p ha,zero r hz,
    sub_zero,le_add_iff_nonneg_right,nonneg]

theorem select_lifted_class {Q U : E → Bool}
    (hQ : binaryIncidence s d (binaryBit ∘ Q) = 0) (hu : Q ≤ U) :
    (∑ P, allocationWeight s d U P * (if liftException s d p q Q U then 1 else 0)) ≤
      4 * ∑ P, allocationWeight s d U P * (if allocatedException s d p q P U then 1 else 0) := by
  by_cases he : liftException s d p q Q U
  · simp only [ite_eq_left he,mul_one]
    obtain ⟨⟨x,hx⟩,ha,hb⟩ := he
    rw [liftBit_eq s d p hQ hu hx] at ha
    refine (allocation_quarter s d _ _ hQ hu ha hb).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => ?_) (by norm_num))
    rcases (allocationWeight_nonneg s d U P).eq_or_lt with hp|hp
    · simp [← hp]
    obtain ⟨hP,hU⟩ := (allocationWeight_pos_iff s d).mp hp
    have hy : fkTwistCompatible s d p P x := fun e h => hx e (Bool.le_iff_imp.mp (hU e) h)
    have he : allocatedException s d p q P U ↔
        seamCharge P (liftedSeam s p x) = 1 ∧ seamCharge P q = 0 := by
      simp only [allocatedException,liftException, show ∃ c, fkTwistCompatible s d p U c from ⟨x,hx⟩,
        show ∃ c, fkTwistCompatible s d p P c from ⟨x,hy⟩,true_and,liftBit_eq s d p hP le_rfl hy]
    simp only [he,le_refl]
  · simp only [ite_eq_right he,mul_zero,Finset.sum_const_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (allocationWeight_nonneg _ _ _ _) (ite_nonneg zero_le_one le_rfl))

variable {J : E → ℝ}

/-- A union estimate for the original exceptional event via the first graph.
The coefficient four is independent of the number of components. -/
theorem pooledMean_select (hJ : 0 ≤ J) :
    pooledMean s d J (fun Q U => if liftException s d p q Q U then 1 else 0) ≤
    (4 * ∑ P, ∑ R, cycleMass s d J P * cycleMass s d J R *
      ∑ ω, reserveWeight J ω *
        (if allocatedException s d p q P (P ⊔ R ⊔ ω) then 1 else 0)) /
      (∑ P, cycleMass s d J P)^2 := by
  have hp : 0 < (∏ e, Real.cosh (J e)) ^ 2 :=
    pow_pos (Finset.prod_pos fun _ _ => Real.cosh_pos _) _
  simp only [pooledMean,LinearMap.coe_mk,AddHom.coe_mk]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_left_comm _ 4, sum_cycleMass_pair_allocation s d J
    (fun Q U _ => if liftException s d p q Q U then 1 else 0),
    sum_cycleMass_pair_allocation s d J (fun _ U P => if allocatedException s d p q P U then 1 else 0),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun Q _ => ?_
  split
  next hQ =>
    rw [mul_left_comm 4,Finset.mul_sum (a := (4:ℝ))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_)
      (parityWeight_nonneg hJ Q)
    rw [mul_left_comm 4]
    exact mul_le_mul_of_nonneg_left (select_lifted_class s d p q hQ le_sup_left)
      (Finset.prod_nonneg fun _ _ => ite_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) zero_le_one)
  · simp

end TFIMCKG
