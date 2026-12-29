module

public import TFIMCKG.TraceMixing
public import Mathlib.Analysis.Matrix.Order
import TFIMCKG.FaithfulAbsorptionReduction
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# The dual trace norm and the Schatten one-norm

A finite spectrum permits taking the reciprocal on the nonzero
eigenvalues and setting it to zero at zero. This gives both directions
of the polar factorization even for a singular matrix.
-/

public section
namespace TFIMCKG.Mixing
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem reciprocal {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ R : Matrix n n ℂ, R.IsHermitian ∧ R * (A * A) = A ∧ ‖A * R‖ ≤ 1 := by
  let f := fun x : ℝ => x⁻¹
  have hf : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn _
  have hi := cfc_id ℝ A hA.isHermitian.isSelfAdjoint
  refine ⟨cfc f A, cfc_predicate f A, ?_, ?_⟩
  · have hsq : cfc (fun x : ℝ => id x * id x) A = A * A := by
      rw [cfc_mul (id : ℝ → ℝ) id A continuousOn_id continuousOn_id, hi]
    rw [← hsq, ← cfc_mul f _ A hf]
    refine (cfc_congr (g := id) ?_).trans hi
    intro x _
    simp only [f, id_eq]
    by_cases hx : x = 0
    · simp [hx]
    · field_simp
  · have h : cfc (fun x : ℝ => id x * f x) A = A * cfc f A := by
      rw [cfc_mul id f A continuousOn_id hf, hi]
    rw [← h]
    refine norm_cfc_le zero_le_one ?_
    intro x _
    by_cases hx : x = 0 <;> simp [f, hx]

private theorem polar (X : Matrix n n ℂ) :
    ∃ U : Matrix n n ℂ, ‖U‖ ≤ 1 ∧ U * CFC.abs X = X ∧ Uᴴ * X = CFC.abs X := by
  let A := CFC.abs X
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X)
  have hsq : Xᴴ * X = A * A := (CFC.abs_mul_abs X).symm
  obtain ⟨R, hR, hr, hb⟩ := reciprocal hA
  let U := X * R
  have hx : Uᴴ * X = A := by
    unfold U
    rw [Matrix.conjTranspose_mul, hR.eq, mul_assoc, hsq]
    exact hr
  have hy : Xᴴ * U = A := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.isHermitian.eq] using congrArg Matrix.conjTranspose hx
  refine ⟨U, ?_, ?_, hx⟩
  · have h : Uᴴ * U = A * R := by
      change Uᴴ * (X * R) = _
      rw [← mul_assoc, hx]
    have hnorm : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, h]
      exact hb
    nlinarith
  · have he : X * (R * A - 1) = 0 := by
      apply (Matrix.conjTranspose_mul_self_mul_eq_zero X _).mp
      rw [mul_sub, mul_one, ← mul_assoc, mul_assoc Xᴴ X R]
      change Xᴴ * U * A - Xᴴ * X = 0
      rw [hy, hsq, sub_self]
    rw [mul_sub, mul_one, ← mul_assoc] at he
    exact sub_eq_zero.mp he

private theorem traceNorm_nonnegative_matrix {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    matrixTraceNorm A = A.trace.re := by
  let c := A.trace.re
  obtain ⟨hc, him⟩ := Complex.nonneg_iff.mp hA.trace_nonneg
  have ht : (c : ℂ) = A.trace := Complex.ext rfl him
  rcases hc.eq_or_lt with he | hp
  · have hz : A = 0 := hA.trace_eq_zero_iff.mp (ht.symm.trans (by simp [c, ← he]))
    rw [hz, Matrix.trace_zero, Complex.zero_re]
    simpa only [zero_smul, abs_zero, zero_mul] using matrixTraceNorm_real_smul 0 A
  · have hn : (c⁻¹ • A).trace = 1 := by
      rw [Matrix.trace_smul, ← ht, Complex.real_smul, Complex.ofReal_inv,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
    have h := matrixTraceNorm_posSemidef_one (hA.smul (inv_pos.mpr hp).le) hn
    rw [matrixTraceNorm_real_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_one₀ hp.ne'] at h
    exact h.symm

private theorem traceNorm_contraction {U : Matrix n n ℂ} (hU : ‖U‖ ≤ 1)
    (X : Matrix n n ℂ) : matrixTraceNorm (U * X) ≤ matrixTraceNorm X := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro Y
  change ‖(Y * (U * X)).trace‖ ≤ matrixTraceNorm X * ‖Y‖
  rw [← mul_assoc, mul_comm (matrixTraceNorm X)]
  exact (norm_trace_mul_le_opNorm_mul_traceNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_mul_le Y U).trans
      (mul_le_of_le_one_right (norm_nonneg Y) hU)) (norm_nonneg _))

/-- The dual trace norm equals the ordinary, unnormalized trace of the
positive absolute value. The matrix may be singular and nonnormal. -/
theorem matrixTraceNorm_eq_trace_abs (X : Matrix n n ℂ) :
    matrixTraceNorm X = (CFC.abs X).trace.re := by
  obtain ⟨U, hU, hx, ha⟩ := polar X
  have hu : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  rw [← traceNorm_nonnegative_matrix (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X))]
  apply le_antisymm
  · simpa only [hx] using traceNorm_contraction hU (CFC.abs X)
  · simpa only [ha] using traceNorm_contraction hu X

/-- Explicit square-root formula for the Schatten one-norm. -/
theorem matrixTraceNorm_eq_trace_sqrt (X : Matrix n n ℂ) :
    matrixTraceNorm X = (CFC.sqrt (Xᴴ * X)).trace.re :=
  matrixTraceNorm_eq_trace_abs X

end TFIMCKG.Mixing

