module

public import TFIMCKG.NewResults.Charge.Fourier

/-!
# A signed estimate for arbitrary sources

For the finite parity comparison in Appendix J.9.4, p. 141, L5402–L5407.
Conditioning a cycle on its exterior produces a prescribed source in the
remaining graph. Ginibre comparison for the corresponding spin product
controls the signed source sum without dividing by the mass of that source.
-/

public section
namespace TFIMCKG

open scoped Classical

theorem abs_simonChar (b : Bool) (a : SimonBit) : |simonChar b a| = 1 := by
  unfold simonChar
  split
  · exact abs_one
  · cases b <;> norm_num [spin]

variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V) {J : E → ℝ}

/-- At fixed disagreement the mixed spin weight is ferromagnetic. The
high-temperature expansion makes every source numerator nonnegative. -/
private theorem sum_simonChar_disagreement_nonneg (hJ : 0 ≤ J) (p : E → Bool)
    (σ : V → SimonBit) (c : SpinConfig V) :
    0 ≤ ∑ x : SpinConfig V, (∏ v, simonChar (x v) (σ v)) *
      (fkSpinWeight s d J x * fkSpinWeight s d (sheetSign p * J) (exteriorSpinXor c x)) := by
  let K := fun e => if c (s e) = (c (d e) ^^ p e) then 2 * J e else 0
  have hK (e : E) : 0 ≤ K e := ite_nonneg (mul_nonneg (by norm_num) (hJ e)) le_rfl
  have he (x : SpinConfig V) :
      fkSpinWeight s d J x * fkSpinWeight s d (sheetSign p * J) (exteriorSpinXor c x) =
        fkSpinWeight s d K x := by
    unfold fkSpinWeight
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Real.exp_add]
    cases hp : p e <;> cases hi : c (s e) <;> cases hj : c (d e) <;>
      simp [K, sheetSign, exteriorSpinXor, hp, hi, hj, spin_not] <;> ring_nf
  simp_rw [he]
  rw [simonSpinWeight_sourceExpansion]
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.cosh_pos _).le)
    (by positivity)) (Finset.sum_nonneg fun f _ => ?_)
  split
  · refine simonWeight_nonneg _ ?_ f
    intro e
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (hK e)) (Real.cosh_pos _).le
  · exact le_rfl

/-- Compare the source characters of a twisted and an ordinary replica.
Moving the character between replicas costs only a disagreement sign. -/
private theorem abs_sum_simonChar_twist_mul_le (hJ : 0 ≤ J) (p : E → Bool)
    (σ : V → SimonBit) :
    let χ := fun x : SpinConfig V => ∏ v, simonChar (x v) (σ v)
    |(∑ x, fkSpinWeight s d J x) * ∑ y, χ y * fkSpinWeight s d (sheetSign p * J) y| ≤
      (∑ x, χ x * fkSpinWeight s d J x) * ∑ y, fkSpinWeight s d (sheetSign p * J) y := by
  intro χ
  have reindex (f g : SpinConfig V → ℝ) :
      (∑ x, f x) * ∑ y, g y = ∑ c, ∑ x, f x * g (exteriorSpinXor c x) := by
    symm
    rw [Finset.sum_comm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hi : Function.Involutive (fun c => exteriorSpinXor c x) :=
      fun c => ((exterior_spin_xor_relation _ c x).mpr rfl).symm
    exact Equiv.sum_comp (hi.toPerm _) (fun y => f x * g y)
  rw [reindex, reindex]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  let t := fun v => !(c v)
  have hχ (x : SpinConfig V) : χ (exteriorSpinXor c x) = χ t * χ x := by
    unfold χ
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rcases simonBit_eq_zero_or_one (σ v) with hv | hv <;> cases hc : c v <;>
      simp [t, exteriorSpinXor, hv, hc, simonChar_zero, simonChar_one, spin_not,
        show spin true = 1 by rfl, show spin false = -1 by rfl]
  have ht : |χ t| = 1 := by simp only [χ, Finset.abs_prod, abs_simonChar, Finset.prod_const_one]
  simp only [hχ, mul_assoc (χ _), mul_left_comm (fkSpinWeight s d J _) (χ _)]
  rw [← Finset.mul_sum, abs_mul, ht, one_mul]
  exact (abs_of_nonneg (sum_simonChar_disagreement_nonneg s d hJ p σ c)).le

/-- The free partition ratio bounds the absolute twist bias for *any*
prescribed boundary, including a boundary of zero unsigned mass. -/
theorem abs_simonSourceSum_sheetSign_mul_le [inst : DecidableEq V] (hJ : 0 ≤ J)
    (p : E → Bool) (σ : V → SimonBit) :
    |simonSourceSum s d (Real.tanh ∘ (sheetSign p * J)) σ| ≤
      signedRatio s d J p * simonSourceSum s d (Real.tanh ∘ J) σ := by
  rw [Subsingleton.elim inst (fun a b : V => Classical.propDecidable (a = b))]
  let _ : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  have hZ (K : E → ℝ) : (∑ x, fkSpinWeight s d K x) = Real.exp (fieldLogZ s d K 0) := by
    rw [fieldLogZ, Real.exp_log
      (disorderedSpinNormalized_den_pos _ (disorderedIsingWeight_pos _ _ _ _))]
    simp only [disorderedIsingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      Real.exp_zero, mul_one]
  have hc : (∏ e, Real.cosh ((sheetSign p * J) e)) = ∏ e, Real.cosh (J e) :=
    Finset.prod_congr rfl fun e _ => by cases he : p e <;> simp [sheetSign, he, Real.cosh_neg]
  have hC : 0 < (∏ e, Real.cosh (J e)) * 2 ^ Fintype.card V :=
    mul_pos (Finset.prod_pos fun _ _ => Real.cosh_pos _) (by positivity)
  have h := abs_sum_simonChar_twist_mul_le s d hJ p σ
  dsimp only at h
  rw [hZ, hZ, simonSpinWeight_sourceExpansion, simonSpinWeight_sourceExpansion,
    hc, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hC,
    mul_left_comm, mul_assoc _ (simonSourceSum _ _ _ _), mul_le_mul_iff_right₀ hC] at h
  rw [signedRatio, Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _),
    mul_comm _ (Real.exp (fieldLogZ s d J 0)), mul_comm (Real.exp (fieldLogZ s d (sheetSign p * J) 0))]
  exact h

end TFIMCKG
