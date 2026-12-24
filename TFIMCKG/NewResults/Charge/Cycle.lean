module

public import TFIMCKG.NewResults.Currents.SumBound
public import TFIMCKG.ExteriorWeylBasis

/-!
# A single parity graph and the independent even reserve

Appendix I.6.1, p. 115, L4744–4755. The mass on one parity graph
omits the common product of hyperbolic cosines. The reserve supplies
a support edge only where both parity graphs leave it absent.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

def cycleMass (P : E → Bool) : ℝ :=
  if binaryIncidence s d (binaryBit ∘ P) = 0 then
    simonWeight (Real.tanh ∘ J) (binaryBit ∘ P) else 0

def reserveWeight (ω : E → Bool) : ℝ :=
  ∏ e, if ω e then Real.tanh (J e)^2 else 1 - Real.tanh (J e)^2

theorem cycleMass_eq (P : E → Bool) :
    cycleMass s d J P =
      if binaryIncidence s d (binaryBit ∘ P) = 0 then
        ∏ e, (if P e then Real.tanh (J e) else 1) else 0 := by
  unfold cycleMass
  split
  · refine Finset.prod_congr rfl fun e _ => ?_
    cases he : P e <;> simp [he,simonLocalWeight]
  · rfl

theorem cycleMass_nonneg (hJ : 0 ≤ J) (P : E → Bool) : 0 ≤ cycleMass s d J P := by
  rw [cycleMass_eq]
  refine ite_nonneg (Finset.prod_nonneg fun e _ => ite_nonneg ?_ zero_le_one) le_rfl
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (hJ e)) (Real.cosh_pos _).le

theorem reserveWeight_nonneg (ω : E → Bool) : 0 ≤ reserveWeight J ω := by
  refine Finset.prod_nonneg fun e _ => ite_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)
  nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.tanh_lt_one (J e)).le)
    (sub_nonneg.mpr (Real.neg_one_lt_tanh (J e)).le)]

theorem sum_reserveWeight : ∑ ω, reserveWeight J ω = 1 := by
  unfold reserveWeight
  rw [← Fintype.prod_sum (fun e (b : Bool) => if b then Real.tanh (J e)^2 else
    1 - Real.tanh (J e)^2)]
  simp

theorem binaryIncidence_xor (P Q : E → Bool) :
    binaryIncidence s d (binaryBit ∘ exteriorSpinXor P Q) =
      binaryIncidence s d (binaryBit ∘ P) + binaryIncidence s d (binaryBit ∘ Q) := by
  rw [← map_add]
  exact congrArg _ (funext fun _ => binaryBit_xor _ _)

theorem seamCharge_xor_left (P Q p : E → Bool) :
    seamCharge (exteriorSpinXor P Q) p = seamCharge P p + seamCharge Q p := by
  simp only [seamCharge,exteriorSpinXor,binaryBit_xor,add_mul,Finset.sum_add_distrib]

end TFIMCKG
