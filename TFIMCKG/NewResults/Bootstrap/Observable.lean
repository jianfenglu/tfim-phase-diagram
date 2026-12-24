module

public import TFIMCKG.NewResults.Bootstrap.Centered

/-!
# Two spin observations in a transfer trace

Appendix I.4–5, pp. 112–114. In a trace with two inserted odd spins
the product of the two leading terms vanishes. Cauchy–Schwarz then
controls the correlation by the nonleading mass at twice the shorter
of the two lengths.
-/

public section
namespace TFIMCKG
namespace TransferSpectrum

private theorem centered_bound {Y : Type} [Fintype Y] (a b v f : Y → ℝ)
    (hf : ∀ z, f z ^ 2 = 1) (h : (∑ z, f z * (v z * v z)) = 0)
    {u t : ℝ} (hv : (∑ z, v z ^ 2) = 1) (ht : (∑ z, b z ^ 2) = 1 + t)
    (ha : (∑ z, (a z - v z) ^ 2) = u) (hb : (∑ z, (b z - v z) ^ 2) = t)
    (htu : t ≤ u) :
    (∑ z, f z * (a z * b z)) ^ 2 ≤ 4 * u * (1 + u) := by
  let x := ∑ z, (a z - v z) * (f z * b z)
  let y := ∑ z, (b z - v z) * (f z * v z)
  have hx : x ^ 2 ≤ u * (1+t) := by
    have hp := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => a z - v z) (fun z => f z * b z)
    simpa only [mul_pow,hf,one_mul,ha,ht] using hp
  have hy : y ^ 2 ≤ t := by
    have hp := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => b z - v z) (fun z => f z * v z)
    simpa only [mul_pow,hf,one_mul,mul_one,hv,hb] using hp
  have he : (∑ z, f z * (a z * b z)) = x + y := by
    rw [← add_zero (x+y), ← h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [he]
  have hu := (sq_nonneg _).trans (hy.trans htu)
  linarith only [hx,hy,htu,mul_le_mul_of_nonneg_left htu hu,sq_nonneg u,sq_nonneg (x-y)]

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}
  (S : TransferSpectrum T) {n m : ℕ}

theorem two_mark_bound (f : X × X → ℝ) (hf : ∀ z, f z ^ 2 = 1)
    (h : (∑ z, f z * (S.leadingEntry z * S.leadingEntry z)) = 0)
    (hn : 1 ≤ n) (hmn : n ≤ m) {C : ℝ}
    (hc : C * (T^(n+m)).trace = ∑ x, ∑ y, f (x,y) * ((T^n) x y * (T^m) y x)) :
    C ^ 2 ≤ 4 * (∑ i, S.ratio i ^ (n+n)) * (1 + ∑ i, S.ratio i ^ (n+n)) := by
  have hm := hn.trans hmn
  have hb := centered_bound (S.normalizedEntry n) (S.normalizedEntry m) S.leadingEntry f
    hf h S.sum_leadingEntry_sq (S.sum_normalizedEntry_sq hm) (S.sum_centeredEntry_sq hn)
    (S.sum_centeredEntry_sq hm) (S.mass_antitone (Nat.add_le_add hmn hmn))
  have he : C * (1 + ∑ i, S.ratio i ^ (n+m)) =
      ∑ z, f z * (S.normalizedEntry n z * S.normalizedEntry m z) := by
    rw [Fintype.sum_prod_type]
    rw [S.trace _ (by omega), ← mul_assoc, mul_right_comm] at hc
    rw [← eq_div_iff (pow_ne_zero _ S.root_pos.ne')] at hc
    rw [hc,pow_add, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← S.normalizedEntry_swap m x y]
    unfold normalizedEntry
    rw [div_mul_div_comm,mul_div_assoc]
  rw [← he,mul_pow] at hb
  exact (le_mul_of_one_le_right (sq_nonneg C) (one_le_pow₀
    (le_add_of_nonneg_right (S.mass_nonneg _)))).trans hb

end TransferSpectrum
end TFIMCKG
