module

public import TFIMCKG.NewResults.Charge.Allocation
public import TFIMCKG.NewResults.Charge.Detect

/-!
# Exact difference of the unsigned cover and the twist

Appendix I.6.1, p. 115, L4736–4742. This finite law consists of
two independent parity graphs and independent even support marks.
The difference is the mass on supports passing the component test
and failing the cycle test.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (p : E → Bool)

def coverMismatch (P R ω : E → Bool) : Prop :=
  supportNeutral s d (exteriorSpinXor P R) (P ⊔ R ⊔ ω) p ∧
    ¬ ∃ x, fkTwistCompatible s d p (P ⊔ R ⊔ ω) x

theorem coverMismatch_of_left {P R ω : E → Bool}
    (hP : binaryIncidence s d (binaryBit ∘ P) = 0)
    (hp : seamCharge P p = 1)
    (hs : supportNeutral s d (exteriorSpinXor P R) (P ⊔ R ⊔ ω) p)
    [Fintype V] [DecidableEq V] : coverMismatch s d p P R ω := by
  refine ⟨hs, fun h => ?_⟩
  have hz := (fkTwistCompatible_iff_cycle s d _ _).mp h P hP
    (le_sup_left.trans le_sup_left)
  exact one_ne_zero (hp.symm.trans hz)

variable [Fintype V] [DecidableEq V] (J : E → ℝ)

private theorem cycleMass_pair_diff (P R : E → Bool) :
    cycleMass s d J P * cycleMass s d J R *
        (∑ ω, reserveWeight J ω *
          (if supportNeutral s d (exteriorSpinXor P R) (P ⊔ R ⊔ ω) p then 1 else 0)) -
      cycleMass s d J P * cycleMass s d J R *
        (∑ ω, reserveWeight J ω *
          (if ∃ x, fkTwistCompatible s d p (P ⊔ R ⊔ ω) x then 1 else 0)) =
    cycleMass s d J P * cycleMass s d J R *
      orderedMeasuredEventMass (reserveWeight J) (coverMismatch s d p P R) := by
  by_cases hP : binaryIncidence s d (binaryBit ∘ P) = 0
  · by_cases hR : binaryIncidence s d (binaryBit ∘ R) = 0
    · have hx : binaryIncidence s d (binaryBit ∘ exteriorSpinXor P R) = 0 := by
        rw [binaryIncidence_xor,hP,hR,add_zero]
      rw [← mul_sub,← Finset.sum_sub_distrib]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun ω _ => ?_)
      by_cases hu : ∃ x, fkTwistCompatible s d p (P ⊔ R ⊔ ω) x
      · have h := supportNeutral_of_compatible s d hx (xor_le_union P R ω) hu
        simp [coverMismatch,hu,h]
      · simp [coverMismatch,hu,mul_ite]
    · simp [cycleMass,hR]
  · simp [cycleMass,hP]

theorem cover_sub_signedRatio :
    (sheetPartition s d J p 0 0 / Real.exp (2 * fieldLogZ s d J 0) - signedRatio s d J p) *
      (∑ P, cycleMass s d J P)^2 =
      ∑ P, ∑ R, cycleMass s d J P * cycleMass s d J R *
        orderedMeasuredEventMass (reserveWeight J) (coverMismatch s d p P R) := by
  have hp := Real.exp_pos (fieldLogZ s d J 0)
  rw [sub_mul,cycleMass_pair_compatible,div_mul_eq_mul_div,two_mul,Real.exp_add,← sq,
    sheetPartition_eq_sum_cycleMass_pair,exp_fieldLogZ_eq_sum_cycleMass,
    mul_pow _ (∑ P, cycleMass s d J P)]
  rw [exp_fieldLogZ_eq_sum_cycleMass] at hp
  have hu := pow_ne_zero 2 hp.ne'
  rw [mul_pow] at hu
  rw [mul_right_comm, mul_div_cancel_left₀ _ hu,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun R _ => cycleMass_pair_diff s d p J P R

end TFIMCKG
