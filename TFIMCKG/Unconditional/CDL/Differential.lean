module
public import TFIMCKG.Unconditional.CDL.ModesDerivative
public import TFIMCKG.EntropyFlowFunctionalDerivative
public import TFIMCKG.TransportGibbsDerivative

/-! # The ambient entropy differential on Hermitian directions

The real differential is identified before the complex frequency expansion.
Hermiticity is needed for the full direction only, so individual matrix
entries can be used without a reality assumption on each summand. -/

@[expose] public noncomputable section
namespace TFIMCKG.CDL
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable {Ω Y H C Δ Γ : Matrix n n ℂ}

def differential (Y Ω Δ Γ : Matrix n n ℂ) : ℂ :=
  (Δ * cfc entropyTraceSquareLogD Y).trace -
    ((Y*Δ+Δ*Y)*cfc Real.log (Ω*Ω)).trace - (Y*Y * refD Ω Γ).trace

theorem differential_re [Nonempty n] (hY : Y.IsHermitian) (hΩ : Ω.PosDef)
    (hΔ : Δ.IsHermitian) (hΓ : Γ.IsHermitian)
    {D : (Matrix n n ℂ × Matrix n n ℂ) →L[ℝ] ℝ}
    (hD : HasFDerivAt entropyFlowEntropyAmbient D (Y,Ω)) :
    D (Δ,Γ) = (differential Y Ω Δ Γ).re := by
  let M := Matrix n n ℂ
  let P : M →L[ℝ] M := entropyTraceHermitianProjection
  let f := ContinuousLinearMap.fst ℝ M M
  let g := ContinuousLinearMap.snd ℝ M M
  have hPΩ : (P Ω).PosDef := by
    unfold P
    rwa [entropyTraceHermitianProjection_self hΩ.isHermitian]
  have hR := (entropyPositiveLog_projected_square_hasFDerivAt P
    entropyTraceHermitianProjection_isHermitian Ω hPΩ).comp (Y,Ω) g.hasFDerivAt
  have hT := (entropyTrace_squareLog_hasFDerivAt Y).comp (Y,Ω) f.hasFDerivAt
  have hP : HasFDerivAt (fun Z => P (f Z)) (P.comp f) (Y,Ω) := (P.comp f).hasFDerivAt
  have hM := transportTraceReal.hasFDerivAt.comp (Y,Ω) ((hP.mul' hP).mul' hR)
  have he : entropyFlowEntropyAmbient = fun Z : M × M =>
      (cfc entropyTraceSquareLog (P (f Z))).trace.re -
      transportTraceReal (P (f Z)*P (f Z)*cfc Real.log (P (g Z)*P (g Z))) :=
    funext entropyFlowEntropyAmbient_split
  rw [he] at hD
  rw [hD.unique (hT.sub hM)]
  change (P Δ * cfc entropyTraceSquareLogD (P Y)).trace.re -
    ((P Y*P Y*logD (P Ω*P Ω) (P Ω*P Γ+P Γ*P Ω)) +
      (P Y*P Δ+P Δ*P Y)*cfc Real.log (P Ω*P Ω)).trace.re = _
  unfold P
  rw [entropyTraceHermitianProjection_self hY, entropyTraceHermitianProjection_self hΔ,
    entropyTraceHermitianProjection_self hΓ, entropyTraceHermitianProjection_self hΩ.isHermitian,
    differential, refD_apply, Matrix.trace_add, Complex.add_re, Complex.sub_re, Complex.sub_re]
  abel

def pairTerm (Y Ω H C : Matrix n n ℂ) : ℂ :=
  differential Y Ω (H*Y*C-C*Y*H) (H*Ω*C-C*Ω*H)

omit [DecidableEq n] in
theorem pairDirection_hermitian (hY : Y.IsHermitian) (hH : H.IsHermitian) (hC : Cᴴ = -C) :
    (H*Y*C-C*Y*H).IsHermitian := by
  change (H*Y*C-C*Y*H)ᴴ = _
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hC, hH.eq, hY.eq,
    Matrix.neg_mul, Matrix.mul_neg, mul_assoc]
  abel

theorem pairTerm_re [Nonempty n] (hY : Y.IsHermitian) (hΩ : Ω.PosDef)
    (hH : H.IsHermitian) (hC : Cᴴ = -C)
    {D : (Matrix n n ℂ × Matrix n n ℂ) →L[ℝ] ℝ}
    (hD : HasFDerivAt entropyFlowEntropyAmbient D (Y,Ω)) :
    D (H*Y*C-C*Y*H,H*Ω*C-C*Ω*H) = (pairTerm Y Ω H C).re :=
  differential_re hY hΩ (pairDirection_hermitian hY hH hC)
    (pairDirection_hermitian hΩ.isHermitian hH hC) hD

theorem pairTerm_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    (Y Ω : Matrix n n ℂ) (H : ι → Matrix n n ℂ) (C : κ → Matrix n n ℂ) :
    pairTerm Y Ω (∑ i, H i) (∑ j, C j) = ∑ i, ∑ j, pairTerm Y Ω (H i) (C j) := by
  have hl (C : Matrix n n ℂ) :
      pairTerm Y Ω (∑ i, H i) C = ∑ i, pairTerm Y Ω (H i) C := by
    simp only [pairTerm, differential, Matrix.sum_mul, Matrix.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, map_sum, Matrix.trace_sum]
  rw [hl]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pairTerm, differential, Matrix.sum_mul, Matrix.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, map_sum, Matrix.trace_sum]

end TFIMCKG.CDL
