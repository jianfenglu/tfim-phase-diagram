module
public import TFIMCKG.DisorderedTracePowerScalar
public import TFIMCKG.EntropyFinite
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Order
/-! Trace-power compression via scalar Jensen in an explicit orthonormal
basis. In particular the denominator argument never drops complex path
terms; it works directly on the positive symmetrized full matrix. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped BigOperators Matrix ComplexOrder Classical

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem disorderedComplex_mul_star_re (z : ℂ) : (z * star z).re=‖z‖^2 := by
  change (z*(starRingEnd ℂ) z).re=_
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem disorderedUnitary_sqRow (U : Matrix n n ℂ) (hU : U*Uᴴ=1) (i : n) :
    (∑ j,‖U i j‖^2)=1 := by
  have hh := congrArg (fun A : Matrix n n ℂ=>(A i i).re) hU
  rw [Matrix.mul_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hh
  simpa only [Matrix.conjTranspose_apply,disorderedComplex_mul_star_re] using hh

private theorem disorderedUnitary_sqColumn (U : Matrix n n ℂ) (hU : Uᴴ*U=1) (j : n) :
    (∑ i,‖U i j‖^2)=1 := by
  have hh := congrArg (fun A : Matrix n n ℂ=>(A j j).re) hU
  rw [Matrix.mul_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hh
  have h (i : n) : (Uᴴ j i*U i j).re=‖U i j‖^2 := by
    rw [mul_comm,Matrix.conjTranspose_apply,disorderedComplex_mul_star_re]
  simpa only [h] using hh

theorem disorderedTracePower_spectrum (B : Matrix n n ℂ) (hB : B.IsHermitian) (m : ℕ) :
    (B^m).trace.re = ∑ j,hB.eigenvalues j^m := by
  let U : Matrix n n ℂ := hB.eigenvectorUnitary
  have hU : Uᴴ*U=1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  rw [←cfc_pow_id (R:=ℝ) B m hB.isSelfAdjoint, hB.cfc_eq (fun x : ℝ=>x^m), Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  change (U * Matrix.diagonal (fun j=>((hB.eigenvalues j^m:ℝ):ℂ))*Uᴴ).trace.re=_
  rw [Matrix.trace_mul_comm,←mul_assoc,hU,one_mul,Matrix.trace_diagonal,Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem disorderedTracePower_diagonal_le (B : Matrix n n ℂ) (hB : B.PosSemidef) (m : ℕ) :
    (∑ i,(B i i).re^m)≤(B^m).trace.re := by
  let U : Matrix n n ℂ := hB.isHermitian.eigenvectorUnitary
  let eigen := hB.isHermitian.eigenvalues
  have hRows : U*Uᴴ=1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hColumns : Uᴴ*U=1 := Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
  have hDiag (i : n) : (B i i).re=∑ j,‖U i j‖^2*eigen j := by
    conv_lhs => rw [hB.isHermitian.spectral_theorem]
    change ((U * Matrix.diagonal (fun j=>(eigen j:ℂ)) * Uᴴ) i i).re=_
    rw [Matrix.mul_apply,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
    change ((U i j * (eigen j:ℂ)) * (starRingEnd ℂ) (U i j)).re=_
    rw [mul_right_comm (U i j) (eigen j:ℂ),Complex.mul_conj,
      ←Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp_rw [hDiag]
  rw [disorderedTracePower_spectrum B hB.isHermitian m]
  exact disorderedPinchedPower_of_spectralWeights (fun i j=>‖U i j‖^2)
    (fun _ _=>sq_nonneg _) (disorderedUnitary_sqRow U hRows)
    (disorderedUnitary_sqColumn U hColumns) eigen hB.eigenvalues_nonneg m

theorem disorderedTracePower_unitary_diagonal_le (B U : Matrix n n ℂ) (hB : B.PosSemidef)
    (hUl : Uᴴ*U=1) (hUr : U*Uᴴ=1) (m : ℕ) :
    (∑ i,((Uᴴ*B*U) i i).re^m)≤(B^m).trace.re := by
  have hC : (Uᴴ*B*U).PosSemidef := hB.conjTranspose_mul_mul_same U
  refine (disorderedTracePower_diagonal_le _ hC m).trans_eq ?_
  have hpow : (Uᴴ*B*U)^m=Uᴴ*B^m*U := by
    induction m with
    | zero => simp [hUl]
    | succ m ih =>
      rw [pow_succ (Uᴴ*B*U),pow_succ B,ih]
      calc
        (Uᴴ*B^m*U)*(Uᴴ*B*U) = Uᴴ*B^m*(U*Uᴴ)*B*U := by noncomm_ring
        _ = Uᴴ*(B^m*B)*U := by rw [hUr,mul_one]; noncomm_ring
  rw [hpow, Matrix.trace_mul_comm,←mul_assoc,hUr,one_mul]

end TFIMCKG
