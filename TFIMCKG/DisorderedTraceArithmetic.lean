module
public import TFIMCKG.DisorderedTraceMatrix
public import Mathlib.Analysis.MeanInequalities
/-! Undo the unit-trace normalization and apply scalar weighted AM–GM
after the analytic matrix trace bound. -/
@[expose] public noncomputable section
namespace TFIMCKG
open NormedSpace
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

private theorem disordered_exp_complex_identity_add (A : Matrix n n ℂ) (c : ℝ) :
    exp (((c:ℂ) • (1 : Matrix n n ℂ))+A) = (Real.exp c:ℂ) • exp A := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hc : Commute ((c:ℂ) • (1 : Matrix n n ℂ)) A := by
    rw [←Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  rw [Matrix.exp_add_of_commute _ _ hc]
  have he : exp ((c:ℂ) • (1 : Matrix n n ℂ)) = (Real.exp c:ℂ) • (1 : Matrix n n ℂ) := by
    have h := NormedSpace.algebraMap_exp_comm (𝕂:=ℂ) (𝔸:=Matrix n n ℂ) (c:ℂ)
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one] at h
    refine h.symm.trans ?_
    rw [←Complex.exp_eq_exp_ℂ,Complex.ofReal_exp]
  rw [he,Matrix.smul_mul,one_mul]

private theorem disordered_matrix_prod_scaled {m : ℕ} (s : Fin m→ℂ) (D : Fin m→Matrix n n ℂ)
    (L : List (Fin m)) :
    (L.map (fun j=>s j • D j)).prod=(L.map s).prod • (L.map D).prod := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons,List.prod_cons,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm ((L.map s).prod)]

theorem disorderedTrace_hermitian_product_le_arithmetic {m : ℕ}
    (D : Fin m→Matrix n n ℂ) (hD : ∀ j,(D j).IsHermitian)
    (x : Fin m→ℝ) (hx : x∈stdSimplex ℝ (Fin m)) :
    ‖disorderedTraceMatrixProduct D (fun i=>(x i:ℂ))‖ ≤
      ∑ j,x j * (exp (D j)).trace.re := by
  let Z (j : Fin m) := (exp (D j)).trace.re
  let B (j : Fin m) := D j - (Real.log (Z j):ℂ) • (1:Matrix n n ℂ)
  have hZ (j : Fin m) : 0<Z j := by
    simpa only [Z,partitionFunction,gibbsWeight,neg_neg] using partitionFunction_pos (-(D j)) (hD j).neg
  have hZc (j : Fin m) : (exp (D j)).trace = (Z j:ℂ) := by
    simpa only [Z,partitionFunction,gibbsWeight,neg_neg] using gibbsWeight_trace (-(D j)) (hD j).neg
  have hB (j : Fin m) : (B j).IsHermitian :=
    (hD j).sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hBZ (j : Fin m) : (exp (B j)).trace=1 := by
    have h : B j=((-Real.log (Z j):ℝ):ℂ) • (1:Matrix n n ℂ)+D j := by
      simp [B,sub_eq_add_neg,neg_smul,add_comm]
    rw [h,disordered_exp_complex_identity_add,Matrix.trace_smul,hZc,smul_eq_mul,
      Real.exp_neg,Real.exp_log (hZ j),Complex.ofReal_inv, inv_mul_cancel₀]
    exact Complex.ofReal_ne_zero.mpr (hZ j).ne'
  have hEx (j : Fin m) : exp ((x j:ℂ) • D j) =
      ((Real.exp (x j*Real.log (Z j)):ℝ):ℂ) • exp ((x j:ℂ) • B j) := by
    have h : (x j:ℂ) • D j =
        ((x j*Real.log (Z j):ℝ):ℂ) • (1:Matrix n n ℂ)+(x j:ℂ) • B j := by
      simp only [B,smul_sub,smul_smul,Complex.ofReal_mul]
      abel
    rw [h,disordered_exp_complex_identity_add]
  let Q (j : Fin m) := Real.exp (x j*Real.log (Z j))
  have hScaled : disorderedTraceMatrixProduct D (fun j=>(x j:ℂ)) =
      (((∏ j : Fin m,Q j):ℝ):ℂ) * disorderedTraceMatrixProduct B (fun j=>(x j:ℂ)) := by
    unfold disorderedTraceMatrixProduct
    simp_rw [hEx]
    rw [disordered_matrix_prod_scaled,Matrix.trace_smul,smul_eq_mul]
    congr 1
    have hList : ((List.finRange m).map (fun j=>(Q j:ℂ))).prod = ∏ j : Fin m,(Q j:ℂ) := by
      rw [←List.prod_toFinset (fun j=> (Q j:ℂ)) (List.nodup_finRange m)]
      congr 1
      ext j
      simp
    rw [hList,Complex.ofReal_prod]
  have hQpos (j : Fin m) : 0≤Q j := (Real.exp_pos _).le
  rw [hScaled,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Finset.prod_nonneg fun j _=>hQpos j)]
  have hp : ∏ j : Fin m,Q j ≤ ∑ j,x j*Z j := by
    have hw := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin m)) x Z
      (fun j _=>hx.1 j) hx.2 (fun j _=>(hZ j).le)
    simp_rw [Real.rpow_def_of_pos (hZ _),mul_comm (Real.log (Z _))] at hw
    exact hw
  exact (mul_le_of_le_one_right (Finset.prod_nonneg fun j _=>hQpos j)
    (disorderedTraceMatrix_normalized B hB hBZ x hx)).trans hp

end TFIMCKG
