module

public import TFIMCKG.NewResults.AspectFree.Odd
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max

/-!
# Largest ratio carrying odd weight

Appendix J.3.6, p. 126, L5055–5063. A mode with nonzero odd projection
bounds the odd trace from below by the full power of its ratio. Even in a
degenerate eigenspace the weight of that particular mode need not be one.
-/

public section

namespace TFIMCKG.TransferSpectrum

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}
  (S : TransferSpectrum T) {P : Equiv.Perm X} (hP : Function.Involutive P)
  (hT : ∀ (n : ℕ) (x y : X), (T ^ n) (P x) (P y) = (T ^ n) x y)

include hP hT

/-- An arbitrarily small positive weight suffices. If the bound failed at
height `H`, the product estimate at multiples of `H` would eventually
contradict the contribution of this single mode. -/
theorem ratio_pow_le_oddMass {i : X} (hi : 0 < S.oddWeight P i) {H : ℕ} (hH : 1 ≤ H) :
    S.ratio i ^ H ≤ S.oddMass P H := by
  by_contra! h
  have h₀ := S.oddMass_nonneg hP hT H
  have hp := h₀.trans_lt h
  have hq := (div_lt_one hp).mpr h
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hi hq
  have hk' := (pow_le_pow_of_le_one (div_nonneg h₀ hp.le) hq.le (Nat.le_succ k)).trans_lt hk
  rw [div_pow, div_lt_iff₀ (pow_pos hp _), ← pow_mul] at hk'
  apply hk'.not_ge
  refine le_trans ?_ (S.oddMass_power_le hP hT hH (Nat.succ_pos k) le_rfl)
  rw [S.oddMass_eq_sum_oddWeight hP hT]
  exact Finset.single_le_sum (f := fun j => S.oddWeight P j * S.ratio j ^ (H * (k + 1)))
    (fun j _ => mul_nonneg (S.oddWeight_nonneg P j) (pow_nonneg (S.ratio_mem j).1 _))
    (Finset.mem_univ i)

/-- Extract the largest ratio among modes with positive odd weight for
each extra step of the transfer. -/
theorem oddMass_add_le_ratio_mul {i : X}
    (hmax : ∀ j, 0 < S.oddWeight P j → S.ratio j ≤ S.ratio i) (n k : ℕ) :
    S.oddMass P (n + k) ≤ S.ratio i ^ k * S.oddMass P n := by
  rw [S.oddMass_eq_sum_oddWeight hP hT, S.oddMass_eq_sum_oddWeight hP hT, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases (S.oddWeight_nonneg P j).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul, mul_zero]
  rw [pow_add, ← mul_assoc, mul_comm (S.ratio i ^ k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (S.ratio_mem j).1 (hmax j hp) k)
    (mul_nonneg hp.le (pow_nonneg (S.ratio_mem j).1 n))

variable {δ C : ℝ} {n m : ℕ}

/-- The difference of the two heights is the exponent on the top odd ratio. -/
theorem exists_odd_ratio_pow_lower (hδ : 0 < δ) (hC : 0 < C) (hnm : n ≤ m)
    (hm : δ ≤ S.oddMass P m) (hn : S.oddMass P n ≤ C) :
    ∃ i, 0 < S.oddWeight P i ∧ (∀ j, 0 < S.oddWeight P j → S.ratio j ≤ S.ratio i) ∧
      δ / C ≤ S.ratio i ^ (m - n) := by
  classical
  let I := Finset.univ.filter fun i => 0 < S.oddWeight P i
  have hI : I.Nonempty := by
    have hs := (hδ.trans_le hm).ne'
    rw [S.oddMass_eq_sum_oddWeight hP hT] at hs
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact ⟨i, Finset.mem_filter.mpr ⟨hi,
      lt_of_le_of_ne (S.oddWeight_nonneg P i) (left_ne_zero_of_mul hne).symm⟩⟩
  obtain ⟨i, hi, hmax⟩ := I.exists_max_image S.ratio hI
  have hu (j : X) (hj : 0 < S.oddWeight P j) :=
    hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  refine ⟨i, (Finset.mem_filter.mp hi).2, hu, (div_le_iff₀ hC).mpr (hm.trans ?_)⟩
  calc
    S.oddMass P m = S.oddMass P (n + (m - n)) := by rw [Nat.add_sub_of_le hnm]
    _ ≤ _ := S.oddMass_add_le_ratio_mul hP hT hu n (m - n)
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (pow_nonneg (S.ratio_mem i).1 _)

/-- Taking the root at a positive height difference gives a lower bound
for the ratio itself. -/
theorem exists_odd_ratio_lower (hδ : 0 < δ) (hC : 0 < C) (hnm : n < m)
    (hm : δ ≤ S.oddMass P m) (hn : S.oddMass P n ≤ C) :
    ∃ i, 0 < S.oddWeight P i ∧ (∀ j, 0 < S.oddWeight P j → S.ratio j ≤ S.ratio i) ∧
      (δ / C) ^ (((m - n : ℕ) : ℝ)⁻¹) ≤ S.ratio i := by
  obtain ⟨i, hi, hmax, hpow⟩ := S.exists_odd_ratio_pow_lower hP hT hδ hC hnm.le hm hn
  refine ⟨i, hi, hmax, (Real.rpow_inv_le_iff_of_pos (div_pos hδ hC).le (S.ratio_mem i).1
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnm))).mpr ?_⟩
  rwa [Real.rpow_natCast]

end TFIMCKG.TransferSpectrum
