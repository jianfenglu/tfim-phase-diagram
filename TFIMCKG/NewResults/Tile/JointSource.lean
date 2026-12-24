module

public import TFIMCKG.NewResults.Tile.Source
public import TFIMCKG.NewResults.Integer.Normalize

/-!
# Integer currents with prescribed sources on a free tile

Appendix J.6.3, p. 131, L5204–5209. Summing the factorial weights
with a given parity retains one hyperbolic cosine per edge, independent
of the sources. These factors cancel in the free correlation ratio.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Finset
open scoped Classical

variable {V E : Type} [Fintype E] (s d : E → V) (J : E → ℝ)

/-- Factorial mass of one integer current whose odd edges have boundary A. -/
def sourceCurrentMass (A : V → SimonBit) (N : E → ℕ) : ℝ :=
  if binaryIncidence s d (binaryBit ∘ integerParity N) = A then
    ∏ e, J e ^ N e / (N e).factorial else 0

/-- Sum over the actual integer edge counts. -/
def sourceCurrentZ (A : V → SimonBit) : ℝ := ∑' N, sourceCurrentMass s d J A N

@[simp] theorem sourceCurrentMass_zero : sourceCurrentMass s d J 0 = neutralCurrentMass s d J := rfl

@[simp] theorem sourceCurrentZ_zero : sourceCurrentZ s d J 0 = neutralCurrentZ s d J := rfl

variable (A : V → SimonBit)

theorem sourceCurrentMass_nonneg (hJ : 0 ≤ J) (N : E → ℕ) :
    0 ≤ sourceCurrentMass s d J A N :=
  ite_nonneg (prod_nonneg fun e _ =>
    div_nonneg (pow_nonneg (hJ e) _) (Nat.cast_nonneg _)) le_rfl

/-- Projection to the odd graph, tested against any function of the parities. -/
theorem hasSum_sourceCurrentMass_parity (F : (E → Bool) → ℝ) :
    HasSum (fun N => sourceCurrentMass s d J A N * F (integerParity N))
      ((∏ e, Real.cosh (J e)) * ∑ P, sourceParityMass s d J A P * F P) := by
  have h := hasSum_product_fibers
    (fun e (n : ℕ) => J e ^ n / n.factorial)
    (fun e (b : Bool) => Real.cosh (J e) * (if b then Real.tanh (J e) else 1))
    (fun _ n => decide (Odd n)) (fun _ b => b)
    (fun e u => by rw [Fintype.sum_ite_eq']; exact hasSum_count_parity _ _)
    (fun P => if binaryIncidence s d (binaryBit ∘ P) = A then F P else 0)
  simp only [sourceCurrentMass, sourceParityMass_eq, prod_mul_distrib, mul_sum,
    ite_zero_mul, mul_ite_zero, mul_assoc] at h ⊢
  exact h

theorem hasSum_sourceCurrentMass :
    HasSum (sourceCurrentMass s d J A)
      ((∏ e, Real.cosh (J e)) * simonSourceSum s d (Real.tanh ∘ J) A) := by
  simpa only [mul_one, sum_sourceParityMass] using
    hasSum_sourceCurrentMass_parity s d J A (fun _ => 1)

theorem sourceCurrentZ_eq_sourceSum :
    sourceCurrentZ s d J A =
      (∏ e, Real.cosh (J e)) * simonSourceSum s d (Real.tanh ∘ J) A :=
  (hasSum_sourceCurrentMass s d J A).tsum_eq

theorem sourceCurrentZ_nonneg (hJ : 0 ≤ J) : 0 ≤ sourceCurrentZ s d J A :=
  tsum_nonneg (sourceCurrentMass_nonneg s d J A hJ)

theorem sourceCurrentZ_pos_iff :
    0 < sourceCurrentZ s d J A ↔ 0 < simonSourceSum s d (Real.tanh ∘ J) A := by
  rw [sourceCurrentZ_eq_sourceSum, mul_pos_iff_of_pos_left (prod_pos fun _ _ => Real.cosh_pos _)]

theorem hasSum_sourceCurrentMass_div (hA : 0 < sourceCurrentZ s d J A) :
    HasSum (fun N => sourceCurrentMass s d J A N / sourceCurrentZ s d J A) 1 := by
  have h := (hasSum_sourceCurrentMass s d J A).div_const (sourceCurrentZ s d J A)
  rwa [← sourceCurrentZ_eq_sourceSum, div_self hA.ne'] at h

end TFIMCKG
