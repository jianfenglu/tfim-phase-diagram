module
public import TFIMCKG.EntropyFlowRotationDerivative
public import TFIMCKG.EntropyTraceFrechet
public import TFIMCKG.EntropyPositiveLogUniform

/-! Real derivative of the precise CKG support entropy functional.
Only the reference is faithful, and the precise off-Hermitian extension
agrees with the supplier used in the entropy direction formula. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Interval

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem entropyFlowHermitianPart_eq_projection (Y : Matrix n n ℂ) :
    entropyFlowHermitianPart Y=entropyTraceHermitianProjection Y := by
  rw [entropyTraceHermitianProjection_apply,entropyFlowHermitianPart]
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,smul_eq_mul]

/-- Agreement is a pointwise identity on the entire ambient pair space,
not just an equality on faithful trial arguments. -/
theorem entropyFlowEntropyAmbient_split (Z : Matrix n n ℂ×Matrix n n ℂ) :
    entropyFlowEntropyAmbient Z=
      let P := entropyTraceHermitianProjection
      let A := P Z.1
      let B := P Z.2
      (cfc entropyTraceSquareLog A).trace.re - ((A*A)*cfc Real.log (B*B)).trace.re := by
  unfold entropyFlowEntropyAmbient squaredTransportEntropy
  rw [entropyFlowHermitianPart_eq_projection,entropyFlowHermitianPart_eq_projection]
  dsimp only
  rw [entropyTrace_cfc_squareLog_eq (entropyTraceHermitianProjection_isHermitian Z.1),
    mul_sub,Matrix.trace_sub,Complex.sub_re]

set_option maxHeartbeats 500000 in
theorem entropyFlowEntropyAmbient_hasFDerivAt [Nonempty n] (Y Ω : Matrix n n ℂ) (hΩ : Ω.PosDef) :
    ∃ D : (Matrix n n ℂ×Matrix n n ℂ)→L[ℝ]ℝ,
      HasFDerivAt entropyFlowEntropyAmbient D (Y,Ω) := by
  let M := Matrix n n ℂ
  let P : M→L[ℝ]M := entropyTraceHermitianProjection
  let tr : M→L[ℝ]ℝ := (RCLike.reCLM (K:=ℂ)).comp
    ((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ)
  let f : M×M→L[ℝ]M := ContinuousLinearMap.fst ℝ M M
  let g : M×M→L[ℝ]M := ContinuousLinearMap.snd ℝ M M
  let A (Z : M×M) := P (f Z)
  let B (Z : M×M) := P (g Z)
  let Z₀ := (Y,Ω)
  have hA : HasFDerivAt A (P.comp f) Z₀ := (P.comp f).hasFDerivAt
  have hΩ' : (P Ω).PosDef := by
    change (entropyTraceHermitianProjection Ω).PosDef
    rwa [entropyTraceHermitianProjection_self hΩ.isHermitian]
  have hp := entropyPositiveLog_projected_square_hasFDerivAt P
    entropyTraceHermitianProjection_isHermitian Ω hΩ'
  have hRef := hp.comp Z₀ g.hasFDerivAt
  have hTrial := (entropyTrace_squareLog_hasFDerivAt Y).comp Z₀ f.hasFDerivAt
  have hMixed := tr.hasFDerivAt.comp Z₀ ((hA.mul' hA).mul' hRef)
  have h := hTrial.sub hMixed
  have he : entropyFlowEntropyAmbient=fun Z : M×M=>
      (cfc entropyTraceSquareLog (A Z)).trace.re-tr ((A Z*A Z)*cfc Real.log (B Z*B Z)) :=
    funext entropyFlowEntropyAmbient_split
  rw [he]
  exact ⟨_,h⟩

end TFIMCKG
