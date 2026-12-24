module
public import TFIMCKG.ExteriorFarTFIMHeatAndSource
public import TFIMCKG.QuantumEntropyPinsker
public import TFIMCKG.RegionalStateDistance

/-! Scalar normalization is kept in the tilted Gibbs direction. It is
Lipschitz for small E around every faithful Q and commutes exactly with
the transported defect; no density lower bound or tilt-norm cap enters. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem exterior_tilt_gibbs_trace_lipschitz
    {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian) :
    matrixTraceNorm ((gibbsDensity R hR).matrix-(gibbsDensity Q hQ).matrix) ≤ ‖R-Q‖ := by
  let σ := gibbsDensity Q hQ
  let γ := gibbsDensity R hR
  let d := matrixTraceNorm (γ.matrix-σ.matrix)
  have h₁ := umegakiEntropy_pinsker γ σ
  have h₂ := umegakiEntropy_pinsker σ γ
  rw [matrixTraceNorm_sub_comm σ.matrix γ.matrix] at h₂
  have hsum : umegakiEntropy γ σ+umegakiEntropy σ γ =
      ((γ.matrix-σ.matrix)*(Q-R)).trace.re := by
    change umegakiEntropy γ (gibbsDensity Q hQ)+umegakiEntropy σ (gibbsDensity R hR)=_
    rw [umegakiEntropy_gibbsDensity,umegakiEntropy_gibbsDensity]
    have he₁ := umegakiEntropy_gibbsDensity γ R hR
    have he₂ := umegakiEntropy_gibbsDensity σ Q hQ
    change umegakiEntropy γ γ = _ at he₁
    change umegakiEntropy σ σ = _ at he₂
    rw [umegakiEntropy_self] at he₁ he₂
    simp only [mul_sub,sub_mul,Matrix.trace_sub,Complex.sub_re]
    linarith only [he₁,he₂]
  have htr : ((γ.matrix-σ.matrix)*(Q-R)).trace.re ≤ d*‖R-Q‖ := by
    apply (Complex.re_le_norm _).trans
    rw [Matrix.trace_mul_comm]
    exact (norm_trace_mul_le_opNorm_mul_traceNorm _ _).trans_eq (by rw [norm_sub_rev];ring)
  have hs : d^2≤d*‖R-Q‖ := by
    change d^2/2≤_ at h₁ h₂
    linarith only [h₁,h₂,hsum,htr]
  change d≤_
  by_cases hd : d=0
  · simp [hd]
  · exact le_of_mul_le_mul_left (show d*d≤d*‖R-Q‖ by simpa only [pow_two] using hs)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd))

theorem exterior_tilt_gibbs_test_lipschitz
    {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian) (X : Matrix n n ℂ) :
    |(((gibbsDensity R hR).matrix-(gibbsDensity Q hQ).matrix)*X).trace.re|≤‖R-Q‖*‖X‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [Matrix.trace_mul_comm,mul_comm ‖R-Q‖ ‖X‖]
  exact (norm_trace_mul_le_opNorm_mul_traceNorm _ _).trans
    (mul_le_mul_of_nonneg_left (exterior_tilt_gibbs_trace_lipschitz hQ hR) (norm_nonneg _))

private theorem exterior_tilt_multiplier_one (left : Bool) :
    exteriorMultiplier left (1:Matrix n n ℂ)=1 := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨X,rfl⟩ := (gaussianVectorizeEquiv n).surjective x
  rw [exteriorMultiplier_apply]
  cases left <;> simp

private theorem exterior_tilt_source_expand {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (X : Matrix n n ℂ) :
    let c := ((gibbsDensity Q hQ).matrix*X).trace.re
    exteriorNormalizedGibbsSource hQ X =
    (-1/4:ℂ) • (exteriorMultiplier true (gibbsSourceScreen Q X)+
      exteriorMultiplier false (gibbsSourceScreen Q X))+((c/2:ℝ):ℂ) • 1 := by
  intro c
  unfold exteriorNormalizedGibbsSource
  change (-1/4:ℂ) • ((exteriorFarMultiplierCLM true)
    (gibbsSourceScreen Q X-(c:ℂ) • (1:Matrix n n ℂ))+
    (exteriorFarMultiplierCLM false) (gibbsSourceScreen Q X-(c:ℂ) • (1:Matrix n n ℂ)))=_
  rw [map_sub,map_sub,map_smul,map_smul]
  change (-1/4:ℂ) •
    ((exteriorMultiplier true (gibbsSourceScreen Q X)-(c:ℂ) • exteriorMultiplier true (1:Matrix n n ℂ))+
    (exteriorMultiplier false (gibbsSourceScreen Q X)-(c:ℂ) • exteriorMultiplier false (1:Matrix n n ℂ)))=_
  simp only [exterior_tilt_multiplier_one,Complex.ofReal_div,Complex.ofReal_ofNat]
  module

/-- Screened-source normalization costs only its scalar bias. For far
dynamics the bias comes from LPPL; for small reinstatement it is paid by
the uniform trace Lipschitz lemma above. -/
theorem exterior_tilt_source_difference_bound
    {Q R : Matrix n n ℂ} (hQ : Q.IsHermitian) (hR : R.IsHermitian) (X : Matrix n n ℂ) :
    ‖exteriorNormalizedGibbsSource hR X-exteriorNormalizedGibbsSource hQ X‖≤
      ‖gibbsSourceScreen R X-gibbsSourceScreen Q X‖/2+
        |(((gibbsDensity R hR).matrix-(gibbsDensity Q hQ).matrix)*X).trace.re|/2 := by
  let σ := (gibbsDensity Q hQ).matrix
  let γ := (gibbsDensity R hR).matrix
  let T := gibbsSourceScreen R X-gibbsSourceScreen Q X
  let c := ((γ-σ)*X).trace.re
  have he : exteriorNormalizedGibbsSource hR X-exteriorNormalizedGibbsSource hQ X =
      (-1/4:ℂ) • (exteriorMultiplier true T+exteriorMultiplier false T)+((c/2:ℝ):ℂ) • 1 := by
    rw [exterior_tilt_source_expand hR X,exterior_tilt_source_expand hQ X]
    dsimp only [T,c]
    simp only [exterior_multiplier_sub,sub_mul,Matrix.trace_sub,Complex.sub_re,Complex.ofReal_div,
      Complex.ofReal_sub,Complex.ofReal_ofNat,σ,γ]
    module
  rw [he]
  apply (norm_add_le ..).trans
  have hA : ‖(-1/4:ℂ) • (exteriorMultiplier true T+exteriorMultiplier false T)‖≤‖T‖/2 := by
    rw [norm_smul,show ‖(-1/4:ℂ)‖=(1/4:ℝ) by norm_num]
    have h := (norm_add_le ..).trans (add_le_add
      (exterior_multiplier_norm_le true T) (exterior_multiplier_norm_le false T))
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)
  have hB : ‖((c/2:ℝ):ℂ) • (1:EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n))‖≤|c|/2 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  exact add_le_add hA hB

/-- The scalar centering disappears from the physical commutator. -/
theorem exterior_tilt_normalized_source_comm_bound
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (X : Matrix n n ℂ)
    (D : EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n)) (a : ℝ)
    (h : ∀ left,
      ‖D*exteriorMultiplier left (gibbsSourceScreen Q X)-
        exteriorMultiplier left (gibbsSourceScreen Q X)*D‖≤a) :
    ‖D*exteriorNormalizedGibbsSource hQ X-exteriorNormalizedGibbsSource hQ X*D‖≤a/2 := by
  let B := exteriorMultiplier true (gibbsSourceScreen Q X)
  let C := exteriorMultiplier false (gibbsSourceScreen Q X)
  have he : D*exteriorNormalizedGibbsSource hQ X-exteriorNormalizedGibbsSource hQ X*D =
      (-1/4:ℂ) • ((D*B-B*D)+(D*C-C*D)) := by
    rw [exterior_tilt_source_expand hQ X]
    apply ContinuousLinearMap.ext
    intro u
    simp only [B,C,mul_apply_eq_comp,sub_apply,add_apply,
      smul_apply,one_apply_eq_self,map_smul,map_add]
    module
  rw [he,norm_smul,show ‖(-1/4:ℂ)‖=(1/4:ℝ) by norm_num]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add (h true) (h false)))
    (by norm_num)).trans_eq (by ring)

end TFIMCKG
