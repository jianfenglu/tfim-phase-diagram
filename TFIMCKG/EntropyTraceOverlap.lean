module
public import TFIMCKG.EntropyKlein
public import TFIMCKG.GaussianCutOperatorNorm

/-! Exact elementary spectral identities needed to differentiate a real
trace spectral function at arbitrary signed Hermitian matrices. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem entropyTraceOverlap_mass {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑i,∑j,eigenbasisOverlap hA hB i j=(Fintype.card n:ℝ) := by
  have h := trace_cfc_mul_eq_sum_overlap hA hB (1:ℝ→ℝ) (1:ℝ→ℝ)
  rw [cfc_one (R:=ℝ) (a:=A) (ha:=hA.isSelfAdjoint),cfc_one (R:=ℝ) (a:=B) (ha:=hB.isSelfAdjoint),
    mul_one,Matrix.trace_one] at h
  simpa only [Pi.one_apply,one_mul,Complex.natCast_re] using h.symm

theorem entropyTraceOverlap_remainder {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f f' : ℝ→ℝ) :
    (cfc f A).trace.re-(cfc f B).trace.re-((A-B)*cfc f' B).trace.re =
      ∑i,∑j,(f (hA.eigenvalues i)-f (hB.eigenvalues j)-
        f' (hB.eigenvalues j)*(hA.eigenvalues i-hB.eigenvalues j))*eigenbasisOverlap hA hB i j := by
  have h₁ := trace_cfc_mul_eq_sum_overlap hA hB f (1:ℝ→ℝ)
  rw [cfc_one (R:=ℝ) (a:=B) (ha:=hB.isSelfAdjoint),mul_one] at h₁
  have h₂ := trace_cfc_mul_eq_sum_overlap hA hB (1:ℝ→ℝ) f
  rw [cfc_one (R:=ℝ) (a:=A) (ha:=hA.isSelfAdjoint),one_mul] at h₂
  have h₃ := trace_cfc_mul_eq_sum_overlap hA hB (fun t:ℝ=>t) f'
  rw [cfc_id' ℝ A hA.isSelfAdjoint] at h₃
  have h₄ := trace_cfc_mul_eq_sum_overlap hA hB (1:ℝ→ℝ) (fun t:ℝ=>t*f' t)
  have hc : ContinuousOn f' (spectrum ℝ B) := by
    rw [hB.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  rw [cfc_one (R:=ℝ) (a:=A) (ha:=hA.isSelfAdjoint),one_mul,
    cfc_mul (fun t:ℝ=>t) f' B continuous_id.continuousOn hc,cfc_id' ℝ B hB.isSelfAdjoint] at h₄
  simp only [Pi.one_apply,one_mul,mul_one] at h₁ h₂ h₄
  rw [sub_mul,Matrix.trace_sub,Complex.sub_re,h₁,h₂,h₃,h₄]
  simp only [←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))

theorem entropyTraceOverlap_sqDistance {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑i,∑j,(hA.eigenvalues i-hB.eigenvalues j)^2*eigenbasisOverlap hA hB i j =
      ‖gaussianVectorizeEquiv n (A-B)‖^2 := by
  have h₁ := trace_cfc_mul_eq_sum_overlap hA hB (fun t:ℝ=>t*t) (1:ℝ→ℝ)
  rw [cfc_mul (fun t:ℝ=>t) (fun t:ℝ=>t),cfc_id' ℝ A hA.isSelfAdjoint,
    cfc_one (R:=ℝ) (a:=B) (ha:=hB.isSelfAdjoint),mul_one] at h₁
  have h₂ := trace_cfc_mul_eq_sum_overlap hA hB (fun t:ℝ=>t) (fun t:ℝ=>t)
  rw [cfc_id' ℝ A hA.isSelfAdjoint,cfc_id' ℝ B hB.isSelfAdjoint] at h₂
  have h₃ := trace_cfc_mul_eq_sum_overlap hA hB (1:ℝ→ℝ) (fun t:ℝ=>t*t)
  rw [cfc_mul (fun t:ℝ=>t) (fun t:ℝ=>t),cfc_id' ℝ B hB.isSelfAdjoint,
    cfc_one (R:=ℝ) (a:=A) (ha:=hA.isSelfAdjoint),one_mul] at h₃
  simp only [Pi.one_apply,one_mul,mul_one] at h₁ h₃
  symm
  rw [gaussianVectorize_norm_sq,←Complex.ofReal_re (gaussianHSNormSq _),
    ←trace_conjTranspose_mul_eq_gaussianHSNormSq,(hA.sub hB).eq]
  calc
    _ = (A*A).trace.re-(A*B).trace.re-(A*B).trace.re+(B*B).trace.re := by
      simp only [mul_sub,sub_mul,Matrix.trace_sub,Complex.sub_re,Matrix.trace_mul_comm B A]
      ring
    _ = _ := by
      rw [h₁,h₂,h₃]
      simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))

end TFIMCKG
