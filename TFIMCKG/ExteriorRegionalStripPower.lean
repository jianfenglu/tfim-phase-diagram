module
public import TFIMCKG.ExteriorRegionalEntropyStrip
public import TFIMCKG.DisorderedTraceMatrix
public import TFIMCKG.ExteriorContourSignal
import all TFIMCKG.OrderedTrotterLimit

/-! Matrix powers needed at the two strips and the square-root
midpoint, together with across-strip finite bounds. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set NormedSpace
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem exterior_regional_exp_log (ρ : FaithfulDensityMatrix n) :
    NormedSpace.exp (matrixLog ρ.matrix ρ.posDef)=ρ.matrix := by
  let D := matrixLog ρ.matrix ρ.posDef
  have he := exterior_exp_smul_add D (1/2:ℂ) (1/2:ℂ)
  rw [show (1/2:ℂ)+(1/2:ℂ)=1 by norm_num,one_smul] at he
  change NormedSpace.exp D=NormedSpace.exp ((1/2:ℂ) • matrixLog ρ.matrix ρ.posDef)*
    NormedSpace.exp ((1/2:ℂ) • matrixLog ρ.matrix ρ.posDef) at he
  exact he.trans (by rw [exterior_half_log_sqrt,
    CFC.sqrt_mul_sqrt_self _ ρ.posDef.posSemidef.nonneg])

theorem exterior_regional_log_lift (ρ : FaithfulDensityMatrix n) (x : ℂ) :
    ρ.matrix*NormedSpace.exp (x • (-matrixLog ρ.matrix ρ.posDef))=
      NormedSpace.exp ((1-x) • matrixLog ρ.matrix ρ.posDef) := by
  let D := matrixLog ρ.matrix ρ.posDef
  have h : NormedSpace.exp ((1:ℂ) • D)=ρ.matrix := by
    rw [one_smul]
    exact exterior_regional_exp_log ρ
  calc
    _ = NormedSpace.exp ((1:ℂ) • D)*NormedSpace.exp (x • (-D)) :=
      congrArg (fun Y=>Y*NormedSpace.exp (x • (-D))) h.symm
    _ = _ := by rw [smul_neg,←neg_smul,←exterior_exp_smul_add]; rfl

theorem exterior_regional_imaginary_unitary (H : Matrix n n ℂ) (hH : H.IsHermitian) (x : ℝ) :
    NormedSpace.exp (((x:ℂ)*Complex.I) • H)∈unitary (Matrix n n ℂ) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  change (((x:ℂ)*Complex.I) • H)ᴴ=-(((x:ℂ)*Complex.I) • H)
  simp [Matrix.conjTranspose_smul,hH.eq]

theorem exterior_regional_norm_exp_of_re_bound (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (z : ℂ) (c : ℝ) (hc : |z.re|≤c) :
    ‖NormedSpace.exp (z • H)‖≤Real.exp (c*‖H‖) := by
  rw [←Complex.re_add_im z,disorderedExpo_complex_coeff_split,
    CStarRing.norm_mul_mem_unitary _ (exterior_regional_imaginary_unitary H hH z.im)]
  apply (norm_banach_exp_le _).trans
  apply Real.exp_le_exp.mpr
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg H)

/-- Modifying a matrix by unitary left/right factors preserves the
dual trace norm, with arbitrary complex input. -/
theorem exterior_regional_traceNorm_unitaries (A U V : Matrix n n ℂ)
    (hU : U∈unitary (Matrix n n ℂ)) (hV : V∈unitary (Matrix n n ℂ)) :
    matrixTraceNorm (U*A*V)=matrixTraceNorm A := by
  have hup (X P R : Matrix n n ℂ) (hP : P∈unitary (Matrix n n ℂ))
      (hR : R∈unitary (Matrix n n ℂ)) :
      matrixTraceNorm (P*X*R)≤matrixTraceNorm X := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro Y
    change ‖(Y*(P*X*R)).trace‖≤matrixTraceNorm X*‖Y‖
    have he : (Y*(P*X*R)).trace=((R*Y*P)*X).trace := calc
      _ = ((Y*P*X)*R).trace := by congr 1; noncomm_ring
      _ = (R*(Y*P*X)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by congr 1; noncomm_ring
    rw [he]
    have h := norm_trace_mul_le_opNorm_mul_traceNorm (R*Y*P) X
    rwa [CStarRing.norm_mul_mem_unitary _ hP,CStarRing.norm_mem_unitary_mul _ hR,mul_comm] at h
  apply le_antisymm (hup A U V hU hV)
  have hU' : star U∈unitary (Matrix n n ℂ) := Unitary.star_mem hU
  have hV' : star V∈unitary (Matrix n n ℂ) := Unitary.star_mem hV
  apply le_trans _ (hup (U*A*V) (star U) (star V) hU' hV')
  rw [show star U*(U*A*V)*star V=(star U*U)*A*(V*star V) by noncomm_ring,
    (Unitary.mem_iff.mp hU).1,(Unitary.mem_iff.mp hV).2,one_mul,mul_one]

end TFIMCKG
