module

public import TFIMCKG.NewResults.Interpolation.Family
public import TFIMCKG.ExteriorWordClockClosure

/-! Upper boundary at height −t. Use the same clock increment and
half-shift defect as the finite-frequency strip theorem. L5781–5784. -/

public section
namespace TFIMCKG
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open NormedSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem shortRoot_heisenberg_add (Q A : Matrix n n ℂ) (t v : ℝ) :
    heisenbergTime Q (heisenbergTime Q A v) t = heisenbergTime Q A (v+t) := by
  unfold heisenbergTime
  rw [← mul_assoc, ← mul_assoc, ← exterior_exp_smul_add, mul_assoc, ← exterior_exp_smul_add]
  push_cast
  rw [mul_add, add_comm (Complex.I * (v : ℂ)), mul_add]

private theorem top_shift (Q A : Matrix n n ℂ) (t : ℝ) :
    let z := (1/2 : ℂ) - Complex.I*t
    regionalExpo Q (-z) * exteriorImaginaryHalf Q A * regionalExpo Q z =
      heisenbergTime Q A t := by
  intro z
  unfold regionalExpo exteriorImaginaryHalf heisenbergTime
  rw [← mul_assoc, ← mul_assoc, ← exterior_exp_smul_add, mul_assoc, ← exterior_exp_smul_add,
    show -z + 1/2 = Complex.I*t by unfold z; ring,
    show -1/2 + z = -Complex.I*t by unfold z; ring]

private theorem top_family_eq (Q A : Matrix n n ℂ) (r : FaithfulDensityMatrix n) (t : ℝ) :
    let z := (1/2 : ℂ) - Complex.I*t
    let H := matrixLog r.matrix r.posDef
    let X := CFC.sqrt r.matrix
    let U := regionalExpo H (-Complex.I * t)
    shortRootFamily Q H (exteriorImaginaryHalf Q A) z =
      Complex.exp (z^2) • (U * (X * exteriorImaginaryHalf Q A -
        heisenbergTime H (heisenbergTime Q A t) t * X)) := by
  intro z H X U
  have he : regionalExpo H z = U * X := by
    unfold U X regionalExpo
    rw [← exterior_half_log_sqrt, ← exterior_exp_smul_add,
      show -Complex.I*(t:ℂ) + 1/2 = z by unfold z; ring]
  have hi : U * exp ((Complex.I * (t:ℂ)) • H) = 1 := by
    unfold U regionalExpo
    rw [← exterior_exp_smul_add, neg_mul, neg_add_cancel, zero_smul, exp_zero]
  rw [shortRootFamily, top_shift, he, mul_sub, ← mul_assoc U X]
  congr 2
  change _ = U * (exp ((Complex.I * (t:ℂ)) • H) * heisenbergTime Q A t * U * X)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hi, one_mul]

theorem shortRoot_hs_eq (X : Matrix n n ℂ) :
    ‖gaussianVectorizeEquiv n X‖ = cutHSNorm X := by
  apply (sq_eq_sq₀ (norm_nonneg _) (cutHSNorm_nonneg _)).mp
  rw [gaussianVectorize_norm_sq, cutHSNorm_sq]

private theorem top_cancel (U X : Matrix n n ℂ) (hu : Uᴴ * U = 1) :
    cutHSNorm (U * X) = cutHSNorm X := by
  apply (sq_eq_sq₀ (cutHSNorm_nonneg _) (cutHSNorm_nonneg _)).mp
  rw [cutHSNorm_sq, cutHSNorm_sq]
  apply Complex.ofReal_injective
  rw [← trace_conjTranspose_mul_eq_gaussianHSNormSq, ← trace_conjTranspose_mul_eq_gaussianHSNormSq,
    Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc Uᴴ, hu, one_mul]

/-- Reduce the upper boundary to the physical half-shift defect
and a real increment of the same finite-frequency contour. -/
theorem shortRootFamily_top_point (Q A : Matrix n n ℂ) (hQ : Q.IsHermitian)
    (r : FaithfulDensityMatrix n) (v t : ℝ) :
    let z := (1/2 : ℂ) - Complex.I*t
    let H := matrixLog r.matrix r.posDef
    let f := exteriorContourSignal Q A r
    ‖gaussianVectorizeEquiv n (shortRootFamily Q H
      (exteriorImaginaryHalf Q (heisenbergTime Q A v)) z)‖ ≤
        ‖Complex.exp (z^2)‖ * (cutHSNorm (f v - f (v - Complex.I/2)) +
          cutHSNorm (f ((v+t : ℝ) : ℂ) - f v)) := by
  intro z H f
  let X := CFC.sqrt r.matrix
  let W := exteriorHamiltonianUnitary H (matrixLog_isHermitian _ _) t *
    exteriorHamiltonianUnitary Q hQ t
  let V := heisenbergTime Q A v
  have hw : (W : Matrix n n ℂ) * V * (W : Matrix n n ℂ)ᴴ = heisenbergTime H
      (heisenbergTime Q V t) t := by
    let B := exteriorHamiltonianUnitary H (matrixLog_isHermitian _ _) t
    let C := exteriorHamiltonianUnitary Q hQ t
    change ((B : Matrix n n ℂ) * (C : Matrix n n ℂ)) * V * ((B : Matrix n n ℂ) * (C : Matrix n n ℂ))ᴴ = _
    unfold B C
    rw [Matrix.conjTranspose_mul, exteriorHamiltonianUnitary_star, exteriorHamiltonianUnitary_star]
    unfold heisenbergTime
    simp only [mul_assoc]
    rfl
  have hu : (regionalExpo H (-Complex.I*t))ᴴ * regionalExpo H (-Complex.I*t) = 1 := by
    rw [neg_mul, ← mul_neg, ← Complex.ofReal_neg]
    exact heisenbergExp_conjTranspose_mul H (matrixLog_isHermitian _ _) (-t)
  have hv : exteriorImaginaryHalf Q V = heisenbergTime Q (exteriorImaginaryHalf Q A) v := by
    simpa only [show (2:ℝ)*(1/2)=1 by norm_num, one_smul] using shortRoot_shift_time Q A (1/2) v
  rw [top_family_eq, map_smul, norm_smul, shortRoot_hs_eq, top_cancel _ _ hu]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hinc := exteriorContourSignal_real_increment Q A hQ r v t
  dsimp only at hinc
  rw [hinc, cutHSNorm_unitary_conjugation, exteriorContourSignal_defect_norm]
  change cutHSNorm (X * exteriorImaginaryHalf Q V - heisenbergTime H (heisenbergTime Q V t) t * X) ≤
    cutHSNorm (V*X - X * heisenbergTime Q (exteriorImaginaryHalf Q A) v) +
      cutHSNorm (((W : Matrix n n ℂ) * V * (W : Matrix n n ℂ)ᴴ - V) * X)
  rw [hw, sub_mul, hv]
  have hneg (Z : Matrix n n ℂ) : cutHSNorm (-Z) = cutHSNorm Z := by
    rw [← shortRoot_hs_eq, ← shortRoot_hs_eq, map_neg, norm_neg]
  rw [← hneg (V * X - _), neg_sub]
  convert cutHSNorm_sub_le (X * heisenbergTime Q (exteriorImaginaryHalf Q A) v - V * X)
    (heisenbergTime H (heisenbergTime Q V t) t * X - V * X) using 2
  rw [sub_sub_sub_cancel_right]

end TFIMCKG
