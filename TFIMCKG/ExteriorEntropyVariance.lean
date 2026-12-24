module
public import TFIMCKG.ExteriorEntropyLocalReturn

/-! The same-exterior variational deficit is controlled by two centered
quadratic expectations. There is no dependence on the exterior dimension. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker
variable {n i o : Type*} [Fintype n] [DecidableEq n] [Fintype i] [DecidableEq i] [Nonempty i]
    [Fintype o] [DecidableEq o] [Nonempty o]

theorem faithful_expectation_sq_le (ρ : FaithfulDensityMatrix n) {T : Matrix n n ℂ} (hT : T.IsHermitian) :
    (ρ.matrix*T).trace.re^2≤(ρ.matrix*(T*T)).trace.re := by
  let m := (ρ.matrix*T).trace.re
  let D := T-m • (1:Matrix n n ℂ)
  have hD : Dᴴ=D := by simp [D,hT.eq,Matrix.conjTranspose_smul]
  have hmat : Dᴴ*D=T*T-(2*m) • T+(m*m) • (1:Matrix n n ℂ) := by
    rw [hD]
    dsimp only [D]
    simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,one_mul,mul_one,two_mul,add_smul]
    abel
  have h := matrix_weighted_trace_mono ρ.posDef.posSemidef (Matrix.posSemidef_conjTranspose_mul_self D).nonneg
  rw [hmat,mul_zero,Matrix.trace_zero,Complex.zero_re,mul_add,mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_one,Matrix.trace_add,Matrix.trace_sub,
      Matrix.trace_smul,Matrix.trace_smul,ρ.trace_one,Complex.add_re,Complex.sub_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,mul_one,Complex.ofReal_re] at h
  dsimp only [m] at h
  linarith only [h]

theorem gibbs_deficit_le_exterior_variance (r τ : FaithfulDensityMatrix (i×o))
    {Q : Matrix (i×o) (i×o) ℂ} (hQ : Q.IsHermitian)
    (hm : exteriorPartialTrace τ.matrix=exteriorPartialTrace r.matrix)
    (V : Matrix o o ℂ) (T : Matrix (i×o) (i×o) ℂ) (hT : T.IsHermitian)
    (hL : matrixLog r.matrix r.posDef+Q=T+(1:Matrix i i ℂ)⊗ₖV)
    {b : ℝ} (hb : 0≤b) (hr : (r.matrix*(T*T)).trace.re≤b^2)
    (hs : ((exteriorReference r).matrix*(T*T)).trace.re≤b^2) :
    umegakiEntropy r (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)≤
      (1+(Fintype.card i:ℝ))*b := by
  let s := exteriorReference r
  let d := (Fintype.card i:ℝ)
  have ht : (T*T).PosSemidef := by simpa only [hT.eq] using Matrix.posSemidef_conjTranspose_mul_self T
  have h := matrix_weighted_trace_mono ht (exteriorReference_domination r τ hm)
  rw [Matrix.trace_mul_comm (T*T) τ.matrix,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,Matrix.trace_mul_comm (T*T) (exteriorReference r).matrix] at h
  have hm₁ := (faithful_expectation_sq_le r hT).trans hr
  have hm₂ := (faithful_expectation_sq_le τ hT).trans (h.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _)))
  have h1 := (abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hb).mp (by simpa only [sq_abs] using hm₁))).2
  have h2 : -(d*b)≤(τ.matrix*T).trace.re := by
    apply (abs_le.mp _).1
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hb)).mp
    rw [sq_abs,mul_pow]
    exact hm₂
  have he : ((r.matrix-τ.matrix)*(matrixLog r.matrix r.posDef+Q)).trace.re=((r.matrix-τ.matrix)*T).trace.re := by
    rw [hL,mul_add,Matrix.trace_add,sub_mul (r.matrix) τ.matrix ((1:Matrix i i ℂ)⊗ₖV),Matrix.trace_sub,exteriorPartialTrace_trace_pair,exteriorPartialTrace_trace_pair,hm,sub_self,add_zero]
  have hid : umegakiEntropy r (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)=
      ((r.matrix-τ.matrix)*T).trace.re-umegakiEntropy τ r := by
    rw [←he,umegakiEntropy_gibbsDensity,umegakiEntropy_gibbsDensity,umegakiEntropy]
    simp only [sub_mul,mul_add,mul_sub,Matrix.trace_sub,Matrix.trace_add,Complex.sub_re,Complex.add_re]
    ring
  rw [hid,sub_mul,Matrix.trace_sub,Complex.sub_re]
  change _≤(1+d)*b
  linarith only [h1,h2,umegakiEntropy_nonneg τ r]

end TFIMCKG
