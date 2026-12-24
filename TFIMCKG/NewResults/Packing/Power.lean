module

public import TFIMCKG.NewResults.Transfer.Excess
public import TFIMCKG.NewResults.Transfer.Seam

/-!
# Exponential trace improvement for open strips

Appendix J.1.2, L4846–4854, and K.2. The transfer may include
arbitrary nonnegative fields on the two faces, held fixed across
the trace direction. A bound at one power controls all its multiples.
-/

public section
namespace TFIMCKG
namespace TransferSpectrum

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}
    (S : TransferSpectrum T) {n m k B : ℕ} {c : ℝ}

theorem mass_le_of_excess (h : S.excess n ≤ Real.log (1+c)) (hc : 0 ≤ c) :
    (∑ i, S.ratio i ^ n) ≤ c := by
  unfold excess at h
  exact le_of_add_le_add_left ((Real.log_le_log_iff
    (add_pos_of_pos_of_nonneg zero_lt_one (S.mass_nonneg _))
    (add_pos_of_pos_of_nonneg zero_lt_one hc)).mp h)

theorem ratio_pow_le_mass (n : ℕ) (i : X) :
    S.ratio i ^ n ≤ ∑ j, S.ratio j ^ n :=
  Finset.single_le_sum (f := fun j => S.ratio j ^ n)
    (fun j _ => pow_nonneg (S.ratio_mem j).1 _) (Finset.mem_univ i)

theorem mass_power_le (h : (∑ i, S.ratio i ^ n) ≤ c) (hk : 1 ≤ k)
    (hm : n*k ≤ m) : (∑ i, S.ratio i ^ m) ≤ c^k := by
  have hc := (S.mass_nonneg n).trans h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  refine (S.mass_antitone hm).trans ?_
  rw [pow_succ' c]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (pow_nonneg hc _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pow_mul,pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (S.ratio_mem i).1 _)
    ((S.ratio_pow_le_mass _ _).trans h) _) (pow_nonneg (S.ratio_mem i).1 _)

theorem ratio_at_scale (h : (∑ i, S.ratio i ^ (n*B)) ≤ c) (hB : 1 ≤ B) (i : X) :
    S.ratio i ^ n ≤ 1 - (1-c) / B := by
  have hi := (S.ratio_pow_le_mass _ i).trans h
  rw [pow_mul] at hi
  have hh := one_add_mul_sub_le_pow ((neg_nonpos.mpr zero_le_one).trans
    (pow_nonneg (S.ratio_mem i).1 n)) B
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [hi,hh]

variable {K g a r : ℝ} {w M : ℕ}

theorem field_excess_le
    (P : TransferSpectrum (openKernel (rowEnergy (w := w) (M := M) K g a r) (columnPair K)))
    (hK : 0 ≤ K) (hg : 0 < g) (ha : 0 ≤ a) (hr : 0 ≤ r) (hn : 1 ≤ n) :
    P.excess n ≤ seamLoss K g 0 M w n :=
  (P.excess_le_doubling hn).trans (row_cover_le_seamLoss hK hg hn M w ha hr)

theorem free_excess_le (P : TransferSpectrum (cylinderTransfer K g 0 w M))
    (hK : 0 ≤ K) (hg : 0 < g) (hn : 1 ≤ n) :
    P.excess n ≤ seamLoss K g 0 M w n := by
  refine (P.excess_le_doubling hn).trans ?_
  have he : (rowEnergy K g 0 0 : RodColumn w M → ℝ) = columnEnergy K g 0 := by
    funext x
    simp [rowEnergy]
  simpa only [he,cylinderTransfer]
    using row_cover_le_seamLoss hK hg hn M w le_rfl le_rfl

end TransferSpectrum

end TFIMCKG
