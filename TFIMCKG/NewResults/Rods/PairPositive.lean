module

public import TFIMCKG.EntropyFinite
public import TFIMCKG.GibbsSquareRoot
public import Mathlib.Analysis.Matrix.Order
import TFIMCKG.ExteriorTiltedRegisterGapBridge
import TFIMCKG.OrderedTrotterKernel

/-!
# Positivity of the two-slice denominator

For Appendix L, pp. 160–161, L5877, compare the full half-period kernel
with the transverse kernel after subtracting a scalar lower bound from
the diagonal potential. All comparisons are entrywise in the spin basis.
-/

public section

namespace TFIMCKG

open NormedSpace
open scoped Matrix ComplexOrder

section Comparison

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On entrywise nonnegative matrices the exponential preserves entrywise order. -/
private theorem exp_apply_le_of_nonneg {A B : Matrix n n ℂ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (i j : n) :
    exp A i j ≤ exp B i j := by
  have hp (k : ℕ) : ∀ a b, (A ^ k) a b ≤ (B ^ k) a b := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro a b
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_le_sum fun c _ =>
        mul_le_mul (hAB a c) (ih c b) (Matrix.pow_apply_nonneg hA k c b)
          ((hA a c).trans (hAB a c))
  have hs (M : Matrix n n ℂ) :
      HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (M ^ k) i j) (exp M i j) :=
    (exp_series_hasSum_exp' (𝕂 := ℝ) M).map (Matrix.entryAddMonoidHom ℂ i j)
      (continuous_id.matrix_elem i j)
  exact hasSum_le (fun k => smul_le_smul_of_nonneg_left (hp k i j) (by positivity))
    (hs A) (hs B)

/-- A real diagonal potential preserves strict positivity of the exponential
when the original generator is entrywise nonnegative. -/
private theorem exp_diagonal_add_apply_pos (d : n → ℝ) {A : Matrix n n ℂ}
    (hA : ∀ i j, 0 ≤ A i j) (i j : n) (hpos : 0 < exp A i j) :
    0 < exp (Matrix.diagonal (fun a => (d a : ℂ)) + A) i j := by
  obtain ⟨c, hc⟩ := (Set.finite_range d).bddBelow
  let D := Matrix.diagonal (fun a => (d a : ℂ))
  let C := algebraMap ℝ (Matrix n n ℂ) c
  have hsub (a b : n) : 0 ≤ (D - C) a b := by
    dsimp only [D, C]
    rw [Matrix.sub_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
    by_cases h : a = b
    · subst b
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.real_smul,
        mul_one, sub_nonneg, Complex.real_le_real]
      exact hc (Set.mem_range_self a)
    · simp [h]
  have h : 0 < exp (D - C + A) i j := by
    refine hpos.trans_le (exp_apply_le_of_nonneg hA ?_ i j)
    intro a b
    rw [Matrix.add_apply]
    exact le_add_of_nonneg_left (hsub a b)
  have he : exp C = Real.exp c • (1 : Matrix n n ℂ) := by
    rw [Real.exp_eq_exp_ℝ, ← Algebra.algebraMap_eq_smul_one, algebraMap_exp_comm]
    rfl
  have hcomm : Commute C (D - C + A) := Algebra.commutes c _
  change 0 < exp (D + A) i j
  rw [show D + A = C + (D - C + A) by abel,
    Matrix.exp_add_of_commute _ _ hcomm, he, Matrix.smul_mul,
    one_mul, Matrix.smul_apply]
  exact smul_pos (Real.exp_pos _) h

end Comparison

/-- The full spin kernel is strictly positive at every positive imaginary time.
The transverse kernel is a product of positive single-site factors. -/
theorem tfim_exp_neg_hamiltonian_apply_pos (L : ℕ) (b : Boundary) (K : ℝ)
    {g t : ℝ} (hg : 0 < g) (ht : 0 < t) (y x : SpinConfig (Site L)) :
    0 < exp (-(t • hamiltonian L b K g)) y x := by
  have htg := mul_pos ht hg
  have hsplit : -(t • hamiltonian L b K g) =
      Matrix.diagonal (fun s => ((t * (K * bondSum b s) : ℝ) : ℂ)) +
        ((t * g : ℝ) : ℂ) • ∑ i : Site L, pauliX i := by
    rw [hamiltonian, smul_add, neg_add]
    congr 1
    · apply Matrix.ext
      intro s r
      by_cases h : s = r <;> simp [h, Complex.real_smul]
    · apply Matrix.ext
      intro s r
      simp only [Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
        Complex.ofReal_neg, Complex.ofReal_mul, neg_mul, mul_neg, neg_neg, mul_assoc]
  rw [hsplit]
  apply exp_diagonal_add_apply_pos
  · intro s r
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    refine mul_nonneg (Complex.zero_le_real.mpr htg.le) (Finset.sum_nonneg ?_)
    intro i _
    unfold pauliX
    split
    · exact zero_le_one
    · exact le_rfl
  · rw [transverseExp_apply, Complex.zero_lt_real]
    refine Finset.prod_pos fun i _ => ?_
    unfold transverseKernelFactor
    split
    · exact Real.cosh_pos _
    · exact Real.sinh_pos_iff.mpr htg

/-- The half-period kernel divided by the positive square root of the
partition function has strictly positive real entries. -/
theorem tfim_gibbsSqrt_apply_pos (L : ℕ) (b : Boundary) (K : ℝ)
    {g : ℝ} (hg : 0 < g) (y x : SpinConfig (Site L)) :
    0 < gibbsSqrt _ (hamiltonian_isHermitian L b K g) y x := by
  rw [gibbsSqrt, Matrix.smul_apply, gibbsWeight]
  exact smul_pos (inv_pos.mpr (Real.sqrt_pos.mpr
    (partitionFunction_pos _ (hamiltonian_isHermitian L b K g))))
    (tfim_exp_neg_hamiltonian_apply_pos L b K hg (by norm_num) y x)

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Appendix L, pp. 160–161, L5877. Every denominator in the two-slice
function is real and strictly positive, for both boundaries and every coupling. -/
theorem tfim_sqrt_gibbsDensity_apply_pos (L : ℕ) (b : Boundary) (K : ℝ)
    {g : ℝ} (hg : 0 < g) (y x : SpinConfig (Site L)) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    (S y x).im = 0 ∧ 0 < (S y x).re := by
  dsimp only
  rw [exterior_tilt_gibbs_sqrt_cfc]
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp (tfim_gibbsSqrt_apply_pos L b K hg y x)
  exact ⟨him.symm, hre⟩

end TFIMCKG
