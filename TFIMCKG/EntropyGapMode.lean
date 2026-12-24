module

public import TFIMCKG.GaussianExactGap
public import TFIMCKG.EntropyQuadraticLower

/-! # Faithful density perturbations in the exact CKG gap eigenspace
KMS detailed balance carries a Hermitian observable eigenmode to a Hermitian
state eigenmode. A short explicit segment in this direction stays faithful.
-/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private theorem one_add_smul_posDef {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (t : ℝ) (ht : 0 ≤ t) (hsmall : t*‖A‖ < 1) : (1+(t : ℂ) • A).PosDef := by
  have hf : IsStrictlyPositive (cfc (fun x : ℝ => 1+t*x) A) := by
    apply (cfc_isStrictlyPositive_iff _ _ (by fun_prop) hA.isSelfAdjoint).mpr
    intro x hx
    have hnorm : |x| ≤ ‖A‖ := by simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hx
    have hh := mul_le_mul_of_nonneg_left (abs_le.mp hnorm).1 ht
    linarith
  have he : cfc (fun x : ℝ => 1+t*x) A = 1+(t : ℂ) • A := by
    change cfc (fun x : ℝ => (1 : ℝ → ℝ) x + (t*·) x) A = _
    rw [cfc_add A (1 : ℝ → ℝ) (t*·), cfc_one ℝ A hA.isSelfAdjoint,
      cfc_const_mul_id t A hA.isSelfAdjoint, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [he] at hf
  exact Matrix.isStrictlyPositive_iff_posDef.mp hf

/-- A nonzero, traceless CKG state eigenmode, in normalization such that the
whole unit segment starting from the genuine Gibbs state stays strictly positive. -/
theorem exists_faithful_Gaussian_state_eigensegment {ι : Type*} [Fintype ι]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι → Matrix n n ℂ)
    (hp : ∀ i, (p i).IsHermitian) (δ : ℝ) (hδ : 0 < δ)
    (he : Module.End.HasEigenvalue (gaussianVectorGenerator hQ p) ((-δ : ℝ) : ℂ)) :
    ∃ B : Matrix n n ℂ, B ≠ 0 ∧ B.trace = 0 ∧
      gaussianGenerator hQ p B = ((-δ : ℝ) : ℂ) • B ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (gibbsState Q hQ + (t : ℂ) • B).PosDef := by
  obtain ⟨A,hA,hA₀,hEig⟩ := exists_hermitian_observable_of_vector_eigenvalue hQ p hp (-δ) he
  let S := gibbsSqrt Q hQ
  let s := 1/(1+‖A‖)
  let B := (s : ℂ) • (S*A*S)
  have hs : 0 < s := by dsimp [s]; positivity
  have hslt : s*‖A‖ < 1 := by
    dsimp [s]; rw [one_div, inv_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hS := gibbsSqrt_posDef Q hQ
  have hB : B ≠ 0 := fun hb =>
    hA₀ (hS.isUnit.mul_right_eq_zero.mp (hS.isUnit.mul_left_eq_zero.mp
      ((smul_eq_zero.mp hb).resolve_left (Complex.ofReal_ne_zero.mpr hs.ne'))))
  have hBEig : gaussianGenerator hQ p B = ((-δ : ℝ) : ℂ) • B := by
    change gaussianGenerator hQ p ((s : ℂ) • (S*A*S)) = _
    rw [gaussianGenerator_smul, gaussianGenerator_gibbs_intertwining hQ p hp A, hEig,
      Matrix.mul_smul, Matrix.smul_mul, smul_comm]
  have htr := congrArg Matrix.trace hBEig
  rw [trace_gaussianGenerator, Matrix.trace_smul, smul_eq_mul] at htr
  refine ⟨B,hB,(mul_eq_zero.mp htr.symm).resolve_left (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hδ.ne')),hBEig,?_⟩
  intro t ht ht'
  have hsmall : (t*s)*‖A‖ < 1 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hs.le (norm_nonneg _)) ht').trans_lt hslt
  have hpD := (one_add_smul_posDef hA (t*s) (mul_nonneg ht hs.le) hsmall).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit hS.isUnit)
  rw [hS.isHermitian.eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, gibbsSqrt_mul_self, Complex.ofReal_mul, ← smul_smul] at hpD
  exact hpD
end TFIMCKG
