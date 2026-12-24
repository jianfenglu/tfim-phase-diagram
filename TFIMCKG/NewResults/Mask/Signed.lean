module

public import TFIMCKG.NewResults.Mask.Bonds
import TFIMCKG.ExteriorWeylBasis

/-!
# Signed bond comparisons for finite zero-field Ising models

The signed-to-ordinary partition ratio decreases when the underlying
ferromagnetic couplings increase. This gives the finite comparison used
for induced disagreement sets in Appendix I.3.1, p. 110, L4595–L4602,
and Appendix K.2, p. 147, L5558.
-/

public noncomputable section
namespace TFIMCKG

variable {V E : Type}

private theorem spin_pair_xor (c x : SpinConfig V) (i j : V) :
    spin (exteriorSpinXor c x i) * spin (exteriorSpinXor c x j) =
      spin (c i) * spin (c j) * (spin (x i) * spin (x j)) := by
  unfold exteriorSpinXor
  cases c i <;> cases c j <;>
    simp only [Bool.false_bne, Bool.true_bne, spin_not, show spin true = 1 by rfl,
      show spin false = -1 by rfl, one_mul, mul_one, neg_mul, mul_neg, neg_neg]

private theorem spin_pair_abs (a b : Bool) : |spin a * spin b| = 1 := by
  cases a <;> cases b <;> norm_num [spin]

variable [Fintype V] [Fintype E] [DecidableEq V] (s d : E → V) {J P : E → ℝ}

/-- Reindex two replicas by their disagreement and the first spin configuration.
The effective coupling on each edge is the sum or difference of the two bonds. -/
private theorem sum_signed_replica (P J : E → ℝ) (F : SpinConfig V → SpinConfig V → ℝ) :
    (∑ x, ∑ y, fkSpinWeight s d P x * fkSpinWeight s d J y * F x y) =
      ∑ c : SpinConfig V, ∑ x, fkSpinWeight s d
        (fun e => P e + J e * (spin (c (s e)) * spin (c (d e)))) x *
          F x (exteriorSpinXor c x) := by
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hinv : Function.Involutive (fun c => exteriorSpinXor c x) :=
    fun c => ((exterior_spin_xor_relation _ c x).mpr rfl).symm
  refine Fintype.sum_equiv (hinv.toPerm _) _ _ fun c => ?_
  refine congrArg (· * F x (exteriorSpinXor c x)) ?_
  change _ = fkSpinWeight s d P x * fkSpinWeight s d J (exteriorSpinXor c x)
  unfold fkSpinWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Real.exp_add, mul_assoc (J e), spin_pair_xor, ← mul_assoc (J e),
    mul_assoc (P e), ← add_mul, mul_assoc]

/-- Ginibre domination for arbitrary signed couplings bounded in modulus by
the ferromagnetic comparison couplings. -/
theorem abs_disorderedIsingZeroTwoPoint_le (h : ∀ e, |J e| ≤ P e) (i j : V) :
    |disorderedIsingZeroTwoPoint s d J i j| ≤ disorderedIsingZeroTwoPoint s d P i j := by
  have hZ (K : E → ℝ) : 0 < ∑ x, fkSpinWeight s d K x :=
    disorderedSpinNormalized_den_pos _ fun _ => Finset.prod_pos fun _ _ => Real.exp_pos _
  simp only [disorderedIsingZeroTwoPoint_eq_mean, disorderedLawMean,
    disorderedSpinNormalized, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [abs_div, abs_of_pos (hZ J), div_le_div_iff₀ (hZ J) (hZ P),
    mul_comm _ (∑ x, fkSpinWeight s d P x), ← abs_of_pos (hZ P), ← abs_mul,
    Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [← mul_assoc (fkSpinWeight s d P _) (fkSpinWeight s d J _),
    mul_right_comm (fkSpinWeight s d P _) _ (fkSpinWeight s d J _)]
  rw [sum_signed_replica s d P J (fun _ y => spin (y i) * spin (y j)),
      sum_signed_replica s d P J (fun x _ => spin (x i) * spin (x j))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  let K := fun e => P e + J e * (spin (c (s e)) * spin (c (d e)))
  have hK (e : E) : 0 ≤ K e := by
    have he : |J e * (spin (c (s e)) * spin (c (d e)))| ≤ P e := by
      rw [abs_mul, spin_pair_abs, mul_one]
      exact h e
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp he).1
  have h₀ := (disorderedIsingZeroTwoPoint_mem_unit s d hK i j).1
  simp only [disorderedIsingZeroTwoPoint_eq_mean, disorderedLawMean,
    disorderedSpinNormalized, div_mul_eq_mul_div, ← Finset.sum_div] at h₀
  rw [le_div_iff₀ (hZ K), zero_mul] at h₀
  simp_rw [spin_pair_xor, mul_left_comm (fkSpinWeight _ _ _ _) (spin (c i) * spin (c j))]
  rw [← Finset.mul_sum, abs_mul, spin_pair_abs, one_mul, abs_of_nonneg h₀]

/-- Increasing nonnegative bonds decreases the log of the signed-to-ordinary
partition ratio, for any fixed edge multipliers of modulus at most one. -/
theorem fieldLogZ_signed_ratio_antitone (hJ : 0 ≤ J) (hJP : J ≤ P)
    {σ : E → ℝ} (hσ : ∀ e, |σ e| ≤ 1) :
    fieldLogZ s d (σ * P) 0 - fieldLogZ s d P 0 ≤
      fieldLogZ s d (σ * J) 0 - fieldLogZ s d J 0 := by
  let U := P - J
  have hU : 0 ≤ U := sub_nonneg.mpr hJP
  have hd (t : ℝ) := (hasDerivAt_fieldLogZ_bonds_zero s d (σ * J) (σ * U) t).sub
    (hasDerivAt_fieldLogZ_bonds_zero s d J U t)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => hd r)
  have hbase (e : E) : 0 ≤ J e + t * U e :=
    add_nonneg (hJ e) (mul_nonneg ht.1.le (hU e))
  have hle (e : E) : |(σ * J) e + t * (σ * U) e| ≤ J e + t * U e := by
    rw [Pi.mul_apply, Pi.mul_apply, mul_left_comm t, ← mul_add, abs_mul,
      abs_of_nonneg (hbase e)]
    exact mul_le_of_le_one_left (hbase e) (hσ e)
  have hend : (fun e => J e + U e) = P := add_sub_cancel J P
  have hsig : (fun e => (σ * J) e + (σ * U) e) = σ * P := by
    change σ * J + σ * U = σ * P
    rw [← mul_add, show J + U = P from hend]
  simp only [sub_zero, div_one, Pi.sub_apply, zero_mul, add_zero, one_mul, hsig, hend] at he
  refine sub_nonpos.mp (he.symm.trans_le (sub_nonpos.mpr ?_))
  refine Finset.sum_le_sum fun e _ => ?_
  have hcorr := abs_disorderedIsingZeroTwoPoint_le s d hle (s e) (d e)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, Pi.mul_apply, abs_mul, abs_of_nonneg (hU e)]
  exact mul_le_mul (mul_le_of_le_one_left (hU e) (hσ e)) hcorr (abs_nonneg _) (hU e)

/-- The zero-field partition is maximal at the ordinary ferromagnetic bonds. -/
theorem fieldLogZ_signed_le (hP : 0 ≤ P) {σ : E → ℝ} (hσ : ∀ e, |σ e| ≤ 1) :
    fieldLogZ s d (σ * P) 0 ≤ fieldLogZ s d P 0 := by
  simpa only [mul_zero, sub_self, sub_nonpos] using
    fieldLogZ_signed_ratio_antitone s d le_rfl hP hσ

end TFIMCKG
