module
public import TFIMCKG.GaussianPhysicalNaturality
public import TFIMCKG.FaithfulAbsorptionReduction
import all TFIMCKG.GaussianPhysicalNaturality
import all TFIMCKG.TraceMixing
import Mathlib.Data.Matrix.Basis

/-! Normalized quantum states in two different finite physical registers.
A unital matrix embedding multiplies the ordinary trace by the ratio
of the two register sizes. This factor cancels between Gibbs normalization
and the trace norm, without any assumption on the spectator dimension. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators
variable {n m ι : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]

section Mat
open scoped Matrix.Norms.Operator

theorem physicalEmbedding_gaussianGenerator (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (he : Function.Injective E)
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (X : Matrix n n ℂ) :
    E (gaussianGenerator hQ p X)=gaussianGenerator (physicalEmbedding_hermitian E hQ) (fun i=>E (p i)) (E X) := by
  simp only [gaussianGenerator,map_add,map_smul,map_sub,map_mul,map_sum,
    gnIntegral E he,gnReal,gnStar,physicalEmbedding_gaussianJump E he,physicalEmbedding_gaussianCoherent E he hQ p hp]

theorem physicalEmbedding_gibbsWeight (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (Q : Matrix n n ℂ) :
    E (gibbsWeight Q)=gibbsWeight (E Q) := by
  have hE : Continuous E := E.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  unfold gibbsWeight
  calc E (NormedSpace.exp (-Q)) = NormedSpace.exp (E (-Q)) := NormedSpace.map_exp E.toAlgHom hE (-Q)
       _ = _ := by rw [map_neg]
end Mat

theorem physicalEmbedding_trace [Nonempty n] (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ)
    (X : Matrix n n ℂ) : (E X).trace = ((Fintype.card m:ℂ)/Fintype.card n)*X.trace := by
  classical
  let e (i j : n) := Matrix.single i j (1:ℂ)
  have em (i j k : n) : e i j*e j k=e i k := by simp [e]
  have diff (i j : n) (hij : i≠j) : (E (e i j)).trace=0 := calc
    _ = (E (e i j)*E (e j j)).trace := by rw [←map_mul,em]
    _ = (E (e j j)*E (e i j)).trace := Matrix.trace_mul_comm ..
    _ = 0 := by rw [←map_mul,show e j j*e i j=0 by simp [e,hij.symm],map_zero,Matrix.trace_zero]
  have same (i j : n) : (E (e i i)).trace=(E (e j j)).trace := calc
    _ = (E (e i j)*E (e j i)).trace := by rw [←map_mul,em]
    _ = (E (e j i)*E (e i j)).trace := Matrix.trace_mul_comm ..
    _ = _ := by rw [←map_mul,em]
  let i₀ := Classical.choice (inferInstance : Nonempty n)
  let r := (E (e i₀ i₀)).trace
  have hs : (Fintype.card m:ℂ)=(Fintype.card n:ℂ)*r := calc
    _ = (E (∑i,e i i)).trace := by rw [show ∑i,e i i=1 from Matrix.sum_single_one,map_one,Matrix.trace_one]
    _ = ∑_i:n,r := by rw [map_sum,Matrix.trace_sum];exact Finset.sum_congr rfl fun i _=>same i i₀
    _ = _ := by simp
  have hr : ((Fintype.card m:ℂ)/Fintype.card n)=r := by
    apply (div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mpr
    simpa only [mul_comm r] using hs
  rw [hr]
  have one (i j : n) : (E (e i j)).trace=r*(e i j).trace := by
    by_cases h : i=j
    · subst j; simpa [e,r] using same i i₀
    · rw [diff i j h,show (e i j).trace=0 from Matrix.trace_single_eq_of_ne i j _ h,mul_zero]
  have any (i j : n) (c : ℂ) : (E (Matrix.single i j c)).trace=r*(Matrix.single i j c).trace := by
    have hx : Matrix.single i j c=c • e i j := by simp [e,Matrix.smul_single]
    rw [hx,map_smul,Matrix.trace_smul,Matrix.trace_smul,one];change c*(r*_) = r*(c*_);ring
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum,Matrix.trace_sum,any,Finset.mul_sum]

theorem physicalEmbedding_partitionFunction [Nonempty n] (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (Q : Matrix n n ℂ) :
    partitionFunction (E Q)=((Fintype.card m:ℝ)/Fintype.card n)*partitionFunction Q := by
  rw [partitionFunction,←physicalEmbedding_gibbsWeight,physicalEmbedding_trace]
  change _ = _ * (gibbsWeight Q).trace.re
  rw [show (Fintype.card m:ℂ)/Fintype.card n=(((Fintype.card m:ℝ)/Fintype.card n : ℝ):ℂ) by push_cast;rfl,Complex.re_ofReal_mul]

theorem physicalEmbedding_gibbsState [Nonempty n] [Nonempty m] (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ)
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) :
    E (gibbsState Q hQ)=((Fintype.card m:ℝ)/Fintype.card n) • gibbsState (E Q) (physicalEmbedding_hermitian E hQ) := by
  have hc : 0<(Fintype.card m:ℝ)/Fintype.card n := by positivity
  simp only [gibbsState,gnReal,physicalEmbedding_gibbsWeight,physicalEmbedding_partitionFunction,smul_smul]
  congr 1
  rw [mul_inv_rev,←mul_assoc _ (partitionFunction Q)⁻¹ _,mul_comm _ (partitionFunction Q)⁻¹,mul_assoc,mul_inv_cancel₀ hc.ne',mul_one]

section Physical
open scoped Matrix.Norms.L2Operator

theorem physicalEmbedding_gaussianStateEvolution [Nonempty n] [Nonempty m]
    (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (he : Function.Injective E)
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian)
    (t : ℝ) (X : Matrix n n ℂ) :
    E (gaussianStateEvolution hQ p t X)=gaussianStateEvolution (physicalEmbedding_hermitian E hQ) (fun i=>E (p i)) t (E X) := by
  rw [gaussianStateEvolution_eq_physical_exp,gaussianStateEvolution_eq_physical_exp]
  let J := E.toAlgHom.toLinearMap.toContinuousLinearMap
  apply endExp_intertwine (J:=J)
  intro A
  change E ((t:ℂ) • gaussianGenerator hQ p A)=(t:ℂ) • gaussianGenerator _ _ (E A)
  rw [map_smul,physicalEmbedding_gaussianGenerator E he hQ p hp]

theorem physicalEmbedding_traceNorm_lower [Nonempty n] [Nonempty m]
    (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (he : Function.Injective E) (X : Matrix n n ℂ) :
    ((Fintype.card m:ℝ)/Fintype.card n)*matrixTraceNorm X ≤ matrixTraceNorm (E X) := by
  let κ := (Fintype.card m:ℝ)/Fintype.card n
  have hk : 0<κ := by dsimp [κ];positivity
  apply (le_div_iff₀' hk).mp
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hk.le)
  intro A
  change ‖(A*X).trace‖≤(matrixTraceNorm (E X)/κ)*‖A‖
  have hh := norm_trace_mul_le_opNorm_mul_traceNorm (E A) (E X)
  rw [←map_mul,physicalEmbedding_trace,norm_mul,NonUnitalStarAlgHom.norm_map E he] at hh
  have hc : (Fintype.card m:ℂ)/Fintype.card n=(κ:ℂ) := by simp [κ]
  rw [hc,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk] at hh
  apply (le_div_iff₀' hk).mpr at hh
  exact hh.trans_eq (by ring)

/-- Trace-distance return for a normalized Gibbs input descends through a
physical embedding with unchanged constant. The evolved Hamiltonian Q
need not be the Hamiltonian H of the tested Gibbs input. -/
theorem physicalEmbedding_gibbs_return [Nonempty n] [Nonempty m]
    (E : Matrix n n ℂ→⋆ₐ[ℂ] Matrix m m ℂ) (he : Function.Injective E)
    {Q H : Matrix n n ℂ} (hQ : Q.IsHermitian) (hH : H.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (t : ℝ) :
    let γ := gibbsState H hH
    let γ' := gibbsState (E H) (physicalEmbedding_hermitian E hH)
    matrixTraceNorm (gaussianStateEvolution hQ p t γ-γ)≤
      matrixTraceNorm (gaussianStateEvolution (physicalEmbedding_hermitian E hQ) (fun i=>E (p i)) t γ'-γ') := by
  intro γ γ'
  let κ := (Fintype.card m:ℝ)/Fintype.card n
  have hk : 0<κ := by dsimp [κ];positivity
  have hg : E γ=κ • γ' := physicalEmbedding_gibbsState E hH
  have h := physicalEmbedding_traceNorm_lower E he (gaussianStateEvolution hQ p t γ-γ)
  rw [map_sub,physicalEmbedding_gaussianStateEvolution E he hQ p hp,hg] at h
  let T := gaussianStateEvolution (physicalEmbedding_hermitian E hQ) (fun i=>E (p i)) t
  have hs : T (κ • γ')=κ • T γ' := by simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul]
  change κ * _ ≤ matrixTraceNorm (T (κ • γ')-κ • γ') at h
  rw [hs,←smul_sub,matrixTraceNorm_real_smul,abs_of_pos hk] at h
  exact (mul_le_mul_iff_right₀ hk).mp h

end Physical
end TFIMCKG
