module

public import TFIMCKG.NewResults.Lift.Expand

/-!
# Expectations for the two cycles and their full support

Appendix J.9.5, L5422–5432. The operator acts on functions of the
aggregate parity and the full support. Multiplying by the ordinary
partition squared recovers the counting-measure expansion.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (s d : E → V) (J : E → ℝ)

def pooledMean : ((E → Bool) → (E → Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun F :=
    (∑ P, ∑ R, cycleMass s d J P * cycleMass s d J R *
      ∑ ω, reserveWeight J ω * F (exteriorSpinXor P R) (P ⊔ R ⊔ ω)) /
        (∑ P, cycleMass s d J P)^2
  map_add' _ _ := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]
  map_smul' c _ := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,
      ← Finset.mul_sum,mul_div_assoc]

theorem pooledMean_scale (F : (E → Bool) → (E → Bool) → ℝ) :
    Real.exp (2 * fieldLogZ s d J 0) * pooledMean s d J F =
    (Fintype.card (SpinConfig V) : ℝ) *
      ∑ Q : E → Bool, if binaryIncidence s d (binaryBit ∘ Q) = 0 then
        parityWeight J Q * ∑ ω, supportWeight s d J Q ω * F Q (Q ⊔ ω)
      else 0 := by
  rw [two_mul,Real.exp_add,← sq,exp_fieldLogZ_eq_sum_cycleMass,mul_pow,
    ← sum_cycleMass_pair _ _ _ F]
  simp only [pooledMean,LinearMap.coe_mk,AddHom.coe_mk]
  rw [mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (sum_cycleMass_pos s d J).ne')]

theorem pooledMean_compatible (p : E → Bool) :
    pooledMean s d J (fun _ U => if ∃ x, fkTwistCompatible s d p U x then 1 else 0) =
      signedRatio s d J p := by
  exact (div_eq_iff (pow_ne_zero 2 (sum_cycleMass_pos s d J).ne')).mpr
    (cycleMass_pair_compatible s d J p).symm

theorem pooledMean_neutral (p : E → Bool) :
    pooledMean s d J (fun Q U => if supportNeutral s d Q U p then 1 else 0) =
    sheetPartition s d J p 0 0 / Real.exp (2 * fieldLogZ s d J 0) := by
  rw [eq_div_iff (Real.exp_pos _).ne',mul_comm,pooledMean_scale,
    sheetPartition_eq_sum_supportWeight]
  have he (Q ω : E → Bool) :
      supportNeutral s d Q (Q ⊔ ω) p ↔ supportNeutral s d Q ω p := by
    simp only [supportNeutral, ← sup_assoc, sup_idem]
  simp only [he,mul_ite,mul_one,mul_zero]

theorem pooledMean_charge (p q : E → Bool) :
    pooledMean s d J (fun Q U => if ∃ x, fkTwistCompatible s d p U x then
      simonChar false (seamCharge Q q) else 0) =
    signedRatio s d J (exteriorSpinXor p q) * signedRatio s d J q := by
  let F := fun Q (_ : E → Bool) => simonChar false (seamCharge Q q)
  have h := sum_cycleMass_pair_char s d J p F
  apply (mul_right_injective₀ (Real.exp_pos (2*fieldLogZ s d J 0)).ne')
  dsimp only
  rw [pooledMean_scale,← h,two_mul,Real.exp_add,← sq,exp_fieldLogZ_eq_sum_cycleMass,
    mul_pow _ (∑ P, cycleMass s d J P),mul_assoc]
  congr 1
  rw [sq,mul_mul_mul_comm, mul_comm _ (signedRatio _ _ _ _), mul_comm _ (signedRatio _ _ _ q),
    signedRatio_mul_sum,signedRatio_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun R _ => ?_
  dsimp only [F]
  rw [← Finset.sum_mul, sum_reserveWeight]
  simp only [seamCharge_xor_left,show exteriorSpinXor p q = (fun e => p e ^^ q e) from rfl,
    seamCharge_xor,simonChar_add]
  ring

theorem pooledMean_lift (p t : E → Bool) :
    pooledMean s d J (fun Q U => if ∃ x, fkTwistCompatible s d p U x then
      simonChar false (liftBit s d p Q U + seamCharge Q t) else 0) =
      (∑ x, ∑ y, signedLiftWeight s d (sheetSign t * J) p x y) /
        Real.exp (2 * fieldLogZ s d J 0) := by
  rw [eq_div_iff (Real.exp_pos _).ne',mul_comm,pooledMean_scale,
    sum_signedLiftWeight_support]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun Q _ => ?_)
  split
  · rw [parityWeight_sheetSign_mul, mul_assoc,Finset.mul_sum,
      Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [supportWeight,prod_cosh_sub_one_sheetSign_mul,simonChar_add]
    split <;> ring
  · rfl

theorem pooledMean_half (p : E → Bool) :
    pooledMean s d J (fun Q U => if ∃ x, fkTwistCompatible s d p U x then
      simonChar false (liftBit s d p Q U) else 0) =
      (∑ x, ∑ y, signedLiftWeight s d J p x y) /
        Real.exp (2 * fieldLogZ s d J 0) := by
  have he : sheetSign (fun _ : E => false) * J = J := by
    funext e
    simp [sheetSign]
  simpa only [seamCharge_false,add_zero,he] using pooledMean_lift s d J p (fun _ => false)

end TFIMCKG
