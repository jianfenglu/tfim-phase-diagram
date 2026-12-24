module
public import TFIMCKG.RegionalDuhamel
import all TFIMCKG.RegionalSemigroupCP

/-! A genuine positive-Choi gain plus two-sided drift gives a
contractive unital Heisenberg flow. The second-order corrected Euler
step is CP; the signed shell differences are never declared CP. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory NormedSpace
open scoped Classical Topology BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev CriticalMatrixEnd (n : Type*) [Fintype n] :=
  Matrix n n ℂ →L[ℂ] Matrix n n ℂ

private theorem criticalDissipativeMatrixStep
    (L G : CriticalMatrixEnd n) (K : Matrix n n ℂ)
    (hL : ∀ A,L A=G A+Kᴴ*A+A*K) (s : ℝ) :
    (1 : CriticalMatrixEnd n)+s•L+s^2•regConj K=regConj (1+s•K)+s•G := by
  ext A : 1
  change A+s•L A+s^2•(Kᴴ*A*K)=(1+s•K)ᴴ*A*(1+s•K)+s•G A
  rw [hL A]
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,
    star_trivial,Matrix.add_mul,Matrix.mul_add,one_mul,mul_one,smul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  abel

theorem criticalDissipativeMatrixExp_choi [Nonempty n]
    (L G : CriticalMatrixEnd n) (K : Matrix n n ℂ)
    (hL : ∀ A,L A=G A+Kᴴ*A+A*K)
    (hG : (entropyChoi G.toLinearMap).PosSemidef) (t : ℝ) (ht : 0≤t) :
    (entropyChoi (exp (t•L)).toLinearMap).PosSemidef := by
  let F (s : ℝ) : CriticalMatrixEnd n := 1+(t*s)•L+(t*s)^2•regConj K
  have hz (T : CriticalMatrixEnd n) : (0 : ℝ)•T=0 := by
    ext A : 1
    change (0 : ℝ)•T A=0
    exact zero_smul ℝ _
  have hF0 : F 0=1 := by simp [F,hz]
  have hf : HasDerivAt F (t•L) 0 := by
    have d : HasDerivAt (fun s : ℝ=>t*s) t 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul t
    simpa [F,hz,Pi.add_def] using
      (((d.smul_const L).const_add (1 : CriticalMatrixEnd n)).add ((d.pow 2).smul_const (regConj K)))
  apply regChoi_limit _ _ (tendsto_chernoff_pow F (t•L) hF0 hf)
  intro k
  apply regChoi_pow
  change (entropyChoi ((1 : CriticalMatrixEnd n)+_•L+_•regConj K).toLinearMap).PosSemidef
  rw [criticalDissipativeMatrixStep L G K hL]
  exact regChoi_sum_smul _ _ _ (mul_nonneg ht (by positivity)) (regChoi_conj _) hG

theorem criticalDissipativeMatrixExp_norm_le_one [Nonempty n]
    (L G : CriticalMatrixEnd n) (K : Matrix n n ℂ)
    (hL : ∀ A,L A=G A+Kᴴ*A+A*K)
    (hG : (entropyChoi G.toLinearMap).PosSemidef)
    (hU : L 1=0) (t : ℝ) (ht : 0≤t) :
    ‖exp (t•L)‖≤1 := by
  let U := exp (t•L)
  have hUd : U 1=1 := by
    apply regExp_apply_fixed
    change t•L 1=0
    rw [hU,smul_zero]
  obtain ⟨Γ,hΓ⟩ := entropyChoi_posSemidef_yields_kraus U.toLinearMap
    (criticalDissipativeMatrixExp_choi L G K hL hG t ht)
  have hΓU : (∑ a,(Γ a)ᴴ*Γ a)=1 := by
    have h := hΓ (1 : Matrix n n ℂ)
    change U 1=entropyKrausChannel Γ 1 at h
    rw [hUd] at h
    simpa [entropyKrausChannel] using h.symm
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  change ‖U.toLinearMap A‖≤‖A‖
  rw [hΓ]
  exact regionalKraus_norm_le Γ hΓU A

end TFIMCKG
