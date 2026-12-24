module

public import TFIMCKG.NewResults.Packing.Power

/-!
# Transfer powers with the leading term removed

For I.4–5, L4647–4712. An observation on two columns at distance r
on a circle of length 4r will be tested against the powers r and 3r.
In squared norm the error after removing the leading term at either
power is at most the nonleading mass at power 2r.
-/

@[expose] public noncomputable section
namespace TFIMCKG
namespace TransferSpectrum
open Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ}
  (S : TransferSpectrum T) {n : ℕ}

def normalizedEntry (n : ℕ) (z : X × X) := (T ^ n) z.1 z.2 / S.root ^ n

def leadingEntry (z : X × X) := S.vec z.1 * S.vec z.2

theorem normalizedEntry_swap (n : ℕ) (x y : X) :
    S.normalizedEntry n (y,x) = S.normalizedEntry n (x,y) := by
  have he : (T^n)ᵀ = T^n := by rw [transpose_pow,S.transpose_eq]
  exact congrArg (· / S.root ^ n) (congrArg (fun A => A x y) he)

theorem sum_leadingEntry_sq : (∑ z, S.leadingEntry z ^ 2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [leadingEntry,mul_pow,← Finset.mul_sum,S.unit,mul_one]

theorem sum_normalizedEntry_sq (hn : 1 ≤ n) :
    (∑ z, S.normalizedEntry n z ^ 2) = 1 + ∑ i, S.ratio i ^ (n+n) := by
  have h (x y) : (T^n) y x = (T^n) x y := by
    have he : (T^n)ᵀ = T^n := by rw [transpose_pow,S.transpose_eq]
    exact congrArg (fun A => A x y) he
  have he (x y) : S.normalizedEntry n (x,y)^2 =
      (T^n) x y * (T^n) y x / S.root ^ (n+n) := by
    simp only [normalizedEntry, h y x, pow_add, sq, div_mul_div_comm]
  rw [Fintype.sum_prod_type]
  simp only [he, ← Finset.sum_div, ← Matrix.mul_apply, ← pow_add]
  change (T^(n+n)).trace / _ = _
  rw [S.trace _ (by omega),mul_div_cancel_left₀ _ (pow_ne_zero _ S.root_pos.ne')]

theorem sum_normalizedEntry_mul_leadingEntry (n : ℕ) :
    (∑ z, S.normalizedEntry n z * S.leadingEntry z) = 1 := by
  have hv : S.vec ⬝ᵥ S.vec = 1 := by simpa only [dotProduct,← sq] using S.unit
  have he (x y) : S.normalizedEntry n (x,y) * S.leadingEntry (x,y) =
      S.vec x * ((T^n) x y * S.vec y) / S.root ^ n := by
    unfold normalizedEntry leadingEntry
    ring
  rw [Fintype.sum_prod_type]
  simp only [he,← Finset.sum_div,← Finset.mul_sum]
  change (S.vec ⬝ᵥ (T^n) *ᵥ S.vec) / S.root ^ n = 1
  rw [S.vec_power,hv,mul_one,div_self (pow_ne_zero _ S.root_pos.ne')]

theorem sum_centeredEntry_sq (hn : 1 ≤ n) :
    (∑ z, (S.normalizedEntry n z - S.leadingEntry z)^2) = ∑ i, S.ratio i ^ (n+n) := by
  simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    S.sum_normalizedEntry_sq hn, S.sum_normalizedEntry_mul_leadingEntry, S.sum_leadingEntry_sq]
  ring

end TransferSpectrum

end TFIMCKG
