module

public import TFIMCKG.NewResults.Charge.Cycle
public import TFIMCKG.NewResults.Integer.Edge

/-!
# The odd graph of a neutral integer current

Appendix I.6.1, p. 115, L4744 and Appendix J.9.1, p. 138, L5363.
The parity constraint counts both ends of every edge. The edge series
can be summed before this constraint is imposed, since the constraint
itself depends only on parity.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

variable {V E : Type}

/-- The odd edges of an integer current. -/
def integerParity (N : E → ℕ) (e : E) : Bool := decide (Odd (N e))

/-- The edges carrying at least one occurrence. -/
def integerSupport (N : E → ℕ) (e : E) : Bool := decide (0 < N e)

@[simp] theorem integerParity_eq_true (N : E → ℕ) (e : E) :
    integerParity N e = true ↔ Odd (N e) :=
  decide_eq_true_iff

@[simp] theorem integerSupport_eq_true (N : E → ℕ) (e : E) :
    integerSupport N e = true ↔ 0 < N e :=
  decide_eq_true_iff

theorem integerParity_le_integerSupport (N : E → ℕ) :
    integerParity N ≤ integerSupport N := by
  intro e
  rw [Bool.le_iff_imp, integerParity_eq_true, integerSupport_eq_true]
  exact Odd.pos

theorem binaryBit_integerParity (N : E → ℕ) (e : E) :
    binaryBit (integerParity N e) = (N e : ZMod 2) := by
  by_cases h : Odd (N e)
  · rw [(integerParity_eq_true N e).mpr h, binaryBit_true, h.natCast_zmod_two]
  · simp [integerParity, h, (Nat.not_odd_iff_even.mp h).natCast_zmod_two]

theorem integerParity_add (N M : E → ℕ) :
    integerParity (N + M) = exteriorSpinXor (integerParity N) (integerParity M) := by
  have hi : Function.Injective binaryBit := by
    intro a b
    cases a <;> cases b <;> decide
  funext e
  apply hi
  rw [exteriorSpinXor, binaryBit_xor, binaryBit_integerParity, binaryBit_integerParity,
    binaryBit_integerParity, Pi.add_apply, Nat.cast_add]

theorem integerSupport_add (N M : E → ℕ) :
    integerSupport (N + M) = integerSupport N ⊔ integerSupport M := by
  funext e
  apply Bool.eq_iff_iff.mpr
  simp

variable [Fintype E] (s d : E → V) (J : E → ℝ)

/-- Testing the odd graph imposes even degree on the labeled occurrences,
including the two endpoints of a loop. -/
theorem binaryIncidence_integerParity (N : E → ℕ) :
    binaryIncidence s d (binaryBit ∘ integerParity N) =
      binaryIncidence (s ∘ (Sigma.fst : CurrentOccurrence N → E))
        (d ∘ (Sigma.fst : CurrentOccurrence N → E)) 1 := by
  rw [binaryIncidence_currentOccurrence_one]
  exact congrArg _ (funext (binaryBit_integerParity N))

/-- Unnormalized factorial weight with the sourceless constraint. -/
def neutralCurrentMass (N : E → ℕ) : ℝ :=
  if binaryIncidence s d (binaryBit ∘ integerParity N) = 0 then
    ∏ e, J e ^ N e / (N e).factorial else 0

theorem neutralCurrentMass_nonneg (hJ : 0 ≤ J) (N : E → ℕ) :
    0 ≤ neutralCurrentMass s d J N :=
  ite_nonneg (Finset.prod_nonneg fun e _ =>
    div_nonneg (pow_nonneg (hJ e) _) (Nat.cast_nonneg _)) le_rfl

/-- Sum the integer current with any real observable of the odd graph.
The common product of hyperbolic cosines is retained. -/
theorem hasSum_neutralCurrentMass_parity (F : (E → Bool) → ℝ) :
    HasSum (fun N => neutralCurrentMass s d J N * F (integerParity N))
      ((∏ e, Real.cosh (J e)) * ∑ P, cycleMass s d J P * F P) := by
  have hs := hasSum_product_fibers
    (fun e (n : ℕ) => J e ^ n / n.factorial)
    (fun e (b : Bool) => Real.cosh (J e) * (if b then Real.tanh (J e) else 1))
    (fun _ n => decide (Odd n)) (fun _ b => b)
    (fun e u => by rw [Fintype.sum_ite_eq']; exact hasSum_count_parity _ _)
    (fun P => if binaryIncidence s d (binaryBit ∘ P) = 0 then F P else 0)
  simp only [neutralCurrentMass, cycleMass_eq, Finset.prod_mul_distrib,
    Finset.mul_sum, ite_zero_mul, mul_ite_zero, mul_assoc] at hs ⊢
  exact hs

end TFIMCKG
