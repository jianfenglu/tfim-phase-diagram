module
public import TFIMCKG.ExteriorRegionalStripPower
public import TFIMCKG.PhysicalEmbeddingState

/-! Normalize an amplified faithful state by the exact trace ratio.
The entropy and reference partition terms cancel for arbitrary faithful
input, not just for an actual thermal input. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators
variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype m] [DecidableEq m] [Nonempty m]

def exteriorRegTraceRatio (n m : Type*) [Fintype n] [Fintype m] : ℝ :=
  (Fintype.card m:ℝ)/Fintype.card n

theorem exterior_reg_trace_ratio_pos : 0<exteriorRegTraceRatio n m := by
  unfold exteriorRegTraceRatio
  positivity

def exteriorRegNormalizedLift (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    (ρ : FaithfulDensityMatrix n) : FaithfulDensityMatrix m :=
  gibbsDensity (E (-matrixLog ρ.matrix ρ.posDef))
    (physicalEmbedding_hermitian E (matrixLog_isHermitian _ _).neg)

private theorem exterior_reg_faithful_ext {ρ τ : FaithfulDensityMatrix n}
    (h : ρ.matrix=τ.matrix) : ρ=τ := by
  cases ρ
  cases τ
  cases h
  rfl

private theorem exterior_reg_density_is_gibbs (ρ : FaithfulDensityMatrix n) :
    gibbsDensity (-matrixLog ρ.matrix ρ.posDef) (matrixLog_isHermitian _ _).neg=ρ := by
  apply exterior_reg_faithful_ext
  have hw : gibbsWeight (-matrixLog ρ.matrix ρ.posDef)=ρ.matrix := by
    unfold gibbsWeight
    rw [neg_neg]
    exact exterior_regional_exp_log ρ
  have hZ : partitionFunction (-matrixLog ρ.matrix ρ.posDef)=1 := by
    unfold partitionFunction
    rw [hw,ρ.trace_one,Complex.one_re]
  change (partitionFunction (-matrixLog ρ.matrix ρ.posDef))⁻¹ •
    gibbsWeight (-matrixLog ρ.matrix ρ.posDef)=ρ.matrix
  rw [hZ,inv_one,one_smul,hw]

theorem exterior_reg_lift_scaled (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    (ρ : FaithfulDensityMatrix n) :
    (exteriorRegNormalizedLift E ρ).matrix =
      (exteriorRegTraceRatio n m)⁻¹ • E ρ.matrix := by
  let κ := exteriorRegTraceRatio n m
  have hκ : 0<κ := exterior_reg_trace_ratio_pos
  have h := physicalEmbedding_gibbsState E (matrixLog_isHermitian ρ.matrix ρ.posDef).neg
  have hρ := congrArg FaithfulDensityMatrix.matrix (exterior_reg_density_is_gibbs ρ)
  change gibbsState (-matrixLog ρ.matrix ρ.posDef) (matrixLog_isHermitian _ _).neg=ρ.matrix at hρ
  rw [hρ] at h
  change E ρ.matrix = κ • (exteriorRegNormalizedLift E ρ).matrix at h
  rw [h,smul_smul,inv_mul_cancel₀ hκ.ne',one_smul]

theorem exterior_reg_lift_log (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    (ρ : FaithfulDensityMatrix n) :
    let R := exteriorRegNormalizedLift E ρ
    matrixLog R.matrix R.posDef=
      E (matrixLog ρ.matrix ρ.posDef)-Real.log (exteriorRegTraceRatio n m) • (1:Matrix m m ℂ) := by
  intro R
  let D := matrixLog ρ.matrix ρ.posDef
  have hz : partitionFunction (-D)=1 := by
    unfold partitionFunction gibbsWeight
    rw [neg_neg,exterior_regional_exp_log ρ,ρ.trace_one,Complex.one_re]
  let hD : (-D).IsHermitian := (matrixLog_isHermitian _ _).neg
  change matrixLog (gibbsState (E (-D)) (physicalEmbedding_hermitian E hD))
    (gibbsState_posDef (E (-D)) (physicalEmbedding_hermitian E hD))=_
  rw [matrixLog_gibbsState,physicalEmbedding_partitionFunction,hz,mul_one,map_neg,neg_neg]
  rfl

private theorem exterior_reg_trace_scaled_pair (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    (ρ : FaithfulDensityMatrix n) (A : Matrix n n ℂ) :
    ((exteriorRegNormalizedLift E ρ).matrix*E A).trace.re=(ρ.matrix*A).trace.re := by
  let κ := exteriorRegTraceRatio n m
  have hκ : 0<κ := exterior_reg_trace_ratio_pos
  rw [exterior_reg_lift_scaled,Matrix.smul_mul,←map_mul,Matrix.trace_smul,physicalEmbedding_trace]
  change (((κ⁻¹:ℝ):ℂ)*(((Fintype.card m:ℂ)/Fintype.card n)*(ρ.matrix*A).trace)).re=_
  rw [show (Fintype.card m:ℂ)/Fintype.card n=(κ:ℂ) by simp [κ,exteriorRegTraceRatio],
    ←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ hκ.ne',Complex.ofReal_one,one_mul]

theorem exterior_reg_lift_relative_entropy (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    (ρ τ : FaithfulDensityMatrix n) :
    umegakiEntropy (exteriorRegNormalizedLift E ρ) (exteriorRegNormalizedLift E τ)=
      umegakiEntropy ρ τ := by
  unfold umegakiEntropy
  rw [exterior_reg_lift_log E ρ,exterior_reg_lift_log E τ]
  rw [show E (matrixLog ρ.matrix ρ.posDef)-Real.log (exteriorRegTraceRatio n m) • (1:Matrix m m ℂ)-
      (E (matrixLog τ.matrix τ.posDef)-Real.log (exteriorRegTraceRatio n m) • 1)=
      E (matrixLog ρ.matrix ρ.posDef-matrixLog τ.matrix τ.posDef) by rw [map_sub]; abel]
  exact exterior_reg_trace_scaled_pair E ρ _

theorem exterior_reg_lift_gibbs_normalized (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) :
    exteriorRegNormalizedLift E (gibbsDensity Q hQ)=
      gibbsDensity (E Q) (physicalEmbedding_hermitian E hQ) := by
  apply exterior_reg_faithful_ext
  rw [exterior_reg_lift_scaled]
  have h := physicalEmbedding_gibbsState E hQ
  change E (gibbsDensity Q hQ).matrix=
      exteriorRegTraceRatio n m • (gibbsDensity (E Q) (physicalEmbedding_hermitian E hQ)).matrix at h
  rw [h,smul_smul,inv_mul_cancel₀ (exterior_reg_trace_ratio_pos (n:=n) (m:=m)).ne',one_smul]

end TFIMCKG
