module

public import TFIMCKG.NewResults.Transfer.Limit
public import TFIMCKG.NewResults.Transfer.Growth

/-!
# Signed and unsigned hard-column transforms

K.1 and K.3.2. Averaging the two diagonal entries in a fixed
orthonormal eigenbasis yields a nonnegative majorant for the
off-diagonal weights. A simultaneous parity basis is unnecessary.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open Matrix

variable {h M : ℕ}

def reverseColumn (h M : ℕ) : Equiv.Perm (RodColumn h M) :=
  Equiv.arrowCongr (Equiv.refl _) (spinReverse (Fin (M+1)))

@[simp] theorem reverseColumn_apply (x : RodColumn h M) (j : Fin h) (t : Fin (M+1)) :
    reverseColumn h M x j t = !(x j t) := rfl

theorem columnEnergy_reverse (K g Y : ℝ) (x : RodColumn h M) :
    columnEnergy K g Y (reverseColumn h M x) = columnEnergy K g Y x := by
  simp only [columnEnergy,rodTimeAction,traceProduct,reverseColumn_apply,spin_not,mul_neg,neg_neg,
    neg_mul]

theorem columnPair_reverse (K : ℝ) (x y : RodColumn h M) :
    columnPair K (reverseColumn h M x) (reverseColumn h M y) = columnPair K x y := by
  simp only [columnPair,traceProduct,reverseColumn_apply,spin_not,mul_neg,neg_neg,neg_mul]

/-- Physical transfer along the first axis, with seam Y along the second. -/
def cylinderTransfer (K g Y : ℝ) (h M : ℕ) :=
  openKernel (columnEnergy (h := h) (M := M) K g Y) (columnPair K)

theorem cylinderTransfer_power_reverse (K g Y : ℝ) (n : ℕ) (x y : RodColumn h M) :
    (cylinderTransfer K g Y h M ^ n) (reverseColumn h M x) (reverseColumn h M y) =
      (cylinderTransfer K g Y h M ^ n) x y := by
  induction n generalizing x y with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply,Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv (reverseColumn h M) _ _ fun z => ?_
    rw [ih]
    simp only [cylinderTransfer,openKernel,Matrix.of_apply,columnEnergy_reverse,columnPair_reverse]

theorem cylinderTransfer_fixed_diag (K g Y : ℝ) (h M n : ℕ) :
    (cylinderTransfer K g Y h M ^ n) (fixedColumn h M true) (fixedColumn h M true) =
    (cylinderTransfer K g Y h M ^ n) (fixedColumn h M false) (fixedColumn h M false) :=
  (cylinderTransfer_power_reverse K g Y n (fixedColumn h M true) (fixedColumn h M true)).symm

namespace TransferSpectrum

variable {X : Type} [Fintype X] [DecidableEq X] {T : Matrix X X ℝ} (S : TransferSpectrum T)

def pinWeight (p q : X) (i : X) :=
  (S.mode i p ^ 2 + S.mode i q ^ 2) / (2 * S.vec p ^ 2)

def crossWeight (p q : X) (i : X) := S.mode i p * S.mode i q / S.vec p ^ 2

theorem abs_crossWeight_le (p q i : X) : |S.crossWeight p q i| ≤ S.pinWeight p q i := by
  have hp := S.vec_pos p
  rw [crossWeight,pinWeight,abs_div,abs_of_pos (sq_pos_of_pos hp),← div_div]
  gcongr
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (S.mode i p + S.mode i q),sq_nonneg (S.mode i p - S.mode i q)]

theorem pinWeight_nonneg (p q i : X) : 0 ≤ S.pinWeight p q i :=
  (abs_nonneg _).trans (S.abs_crossWeight_le p q i)

theorem power_cross {p q : X} (hd : ∀ n : ℕ, (T ^ n) p p = (T ^ n) q q) (n : ℕ) :
    (T ^ n) p q =
      S.root ^ n * S.vec p ^ 2 * columnTransform S.ratio (S.crossWeight p q) n := by
  have hp := S.vec_pos p
  have he (i) : S.vec p ^ 2 * (S.crossWeight p q i * S.ratio i ^ n) =
      S.mode i p * S.mode i q * S.ratio i ^ n := by
    unfold crossWeight
    field_simp
  rw [S.power,← S.vec_eq_of_diag hd,mul_assoc,columnTransform,mul_add (S.vec p^2),mul_one,Finset.mul_sum]
  simp only [he]
  rw [sq]

theorem power_pin {p q : X} (hd : ∀ n : ℕ, (T ^ n) p p = (T ^ n) q q) (n : ℕ) :
    (T ^ n) p p =
      S.root ^ n * S.vec p ^ 2 * columnTransform S.ratio (S.pinWeight p q) n := by
  have hp := S.vec_pos p
  have he (i) : S.vec p ^ 2 * (S.pinWeight p q i * S.ratio i ^ n) =
      (S.mode i p * S.mode i p * S.ratio i ^ n + S.mode i q * S.mode i q * S.ratio i ^ n) / 2 := by
    unfold pinWeight
    field_simp
  rw [mul_assoc,columnTransform,mul_add,mul_one,Finset.mul_sum]
  simp only [he,← Finset.sum_div,Finset.sum_add_distrib]
  have ht := S.power n q q
  rw [← S.vec_eq_of_diag hd,← hd] at ht
  linear_combination (S.power n p p) / 2 + ht / 2

end TransferSpectrum

end TFIMCKG
