module

public import TFIMCKG.NewResults.Currents.Affine
public import TFIMCKG.NewResults.Mask.Double
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Parity and support of two replicas

I.2.1, L4542–4552. Use two binary labels on each edge. Q records
the odd part. A positive even mark ω is allowed also on Q, where its
two choices add back the factor cosh(2J) in sinh(2J). The connectivity
test uses the union of the two sets.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open scoped Classical

def binaryBit (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem binaryBit_false : binaryBit false = 0 := rfl
@[simp] theorem binaryBit_true : binaryBit true = 1 := rfl

theorem binaryBit_xor (a b : Bool) : binaryBit (a ^^ b) = binaryBit a + binaryBit b := by
  cases a <;> cases b <;> decide

variable {V E : Type} [Fintype V] [Fintype E] (s d : E → V)

/-- Binary flux of an odd subgraph through an arbitrary seam. -/
def seamCharge (Q p : E → Bool) : ZMod 2 :=
  ∑ e, binaryBit (Q e) * binaryBit (p e)

/-- Every union of support components has zero aggregate seam charge.
Testing a single component suffices by additivity. -/
def supportNeutral (Q ω p : E → Bool) : Prop :=
  ∀ c : V → Bool, fkColorCompatible s d (Q ⊔ ω) c →
    (∑ e, binaryBit (Q e) * binaryBit (p e) * binaryBit (c (s e))) = 0

def parityWeight (J : E → ℝ) (Q : E → Bool) : ℝ :=
  ∏ e, if Q e then Real.tanh (2 * J e) else 1

def supportWeight (J : E → ℝ) (Q ω : E → Bool) : ℝ :=
  (2 : ℝ) ^ Fintype.card (Quotient (fkClusterSetoid s d (Q ⊔ ω))) *
    ∏ e, if ω e then Real.cosh (2 * J e) - 1 else 1

theorem parityWeight_nonneg {J : E → ℝ} (hJ : 0 ≤ J) (Q : E → Bool) :
    0 ≤ parityWeight J Q := by
  refine Finset.prod_nonneg fun i _ => ?_
  split
  · rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (by norm_num) (hJ i)))
      (Real.cosh_pos _).le
  · exact zero_le_one

theorem supportWeight_nonneg (J : E → ℝ) (Q ω : E → Bool) :
    0 ≤ supportWeight s d J Q ω := by
  refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)
  split
  · exact sub_nonneg.mpr (Real.one_le_cosh _)
  · exact zero_le_one

end TFIMCKG
