module

public import TFIMCKG.NewResults.Transfer.Perron
public import TFIMCKG.NewResults.Transfer.Pin

/-!
# Finite trace remainders

The logarithmic remainder after subtracting the Perron contribution
is nonnegative and decreases with length. A doubling comparison on
the same matrix bounds it with no limit in the length.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open Matrix

theorem exists_columnSpectrum {K : ℝ} (hK : 0 ≤ K) {h M : ℕ} (E : RodColumn h M → ℝ) :
    Nonempty (TransferSpectrum (openKernel E (columnPair K))) :=
  exists_transferSpectrum (openKernel_posSemidef_columnPair hK E) (openKernel_pos E K)

theorem exists_cylinderSpectrum {K : ℝ} (hK : 0 ≤ K) (g Y : ℝ) (h M : ℕ) :
    Nonempty (TransferSpectrum (cylinderTransfer K g Y h M)) :=
  exists_columnSpectrum hK _

namespace TransferSpectrum

variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}
    (S : TransferSpectrum A) {n m : ℕ}

def excess (n : ℕ) := Real.log (1 + ∑ i, S.ratio i ^ n)

theorem mass_nonneg (n : ℕ) : 0 ≤ ∑ i, S.ratio i ^ n :=
  Finset.sum_nonneg fun i _ => pow_nonneg (S.ratio_mem i).1 _

theorem mass_antitone (hm : m ≤ n) : (∑ i, S.ratio i ^ n) ≤ ∑ i, S.ratio i ^ m :=
  Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one (S.ratio_mem i).1 (S.ratio_mem i).2.le hm

theorem excess_nonneg (n : ℕ) : 0 ≤ S.excess n :=
  Real.log_nonneg (le_add_of_nonneg_right (S.mass_nonneg n))

theorem excess_antitone : Antitone S.excess := by
  intro m n h
  exact Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (S.mass_nonneg n))
    (add_le_add le_rfl (S.mass_antitone h))

theorem log_trace (hn : 1 ≤ n) :
    Real.log (Matrix.trace (A ^ n)) = n * Real.log S.root + S.excess n := by
  rw [S.trace n hn, Real.log_mul (pow_ne_zero _ S.root_pos.ne')
    (add_pos_of_pos_of_nonneg zero_lt_one (S.mass_nonneg n)).ne', Real.log_pow]
  rfl

theorem excess_le_doubling (hn : 1 ≤ n) :
    S.excess n ≤ 2 * Real.log (Matrix.trace (A ^ n)) - Real.log (Matrix.trace (A ^ (n+n))) := by
  rw [S.log_trace hn,S.log_trace (by omega : 1 ≤ n+n),Nat.cast_add]
  linarith only [S.excess_antitone (by omega : n ≤ n+n)]

include S in
theorem log_trace_le (hm : 1 ≤ m) (hmn : m ≤ n) :
    (m : ℝ) * Real.log (Matrix.trace (A ^ n)) ≤ n * Real.log (Matrix.trace (A ^ m)) := by
  rw [S.log_trace hm,S.log_trace (hm.trans hmn)]
  have hle : (m:ℝ) ≤ n := by exact_mod_cast hmn
  linarith only [mul_le_mul hle (S.excess_antitone hmn) (S.excess_nonneg n)
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end TransferSpectrum

end TFIMCKG
