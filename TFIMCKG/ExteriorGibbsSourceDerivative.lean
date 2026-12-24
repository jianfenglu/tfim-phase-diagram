module
public import TFIMCKG.ExteriorTransportSummability
public import TFIMCKG.TransportGibbsScreenDerivative

/-! Identify the exact norm-series source with the differentiated normalized
physical Gibbs amplitude, in the same doubled vector coordinates. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem exterior_normalized_source_apply_gibbs {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (V : Matrix n n ℂ) :
    let Y := gibbsSqrt Q hQ
    let c := ((gibbsState Q hQ)*V).trace.re
    let B := gibbsSourceScreen Q V
    exteriorNormalizedGibbsSource hQ V (gaussianVectorizeEquiv n Y) =
      gaussianVectorizeEquiv n ((-1/4:ℝ) • (B*Y+Y*B)+(c/2) • Y) := by
  intro Y c B
  let D := B-(c:ℂ) • (1:Matrix n n ℂ)
  change (-1/4:ℂ) • (exteriorMultiplier true D (gaussianVectorizeEquiv n Y)+
    exteriorMultiplier false D (gaussianVectorizeEquiv n Y))=_
  simp only [exteriorMultiplier_apply,if_pos rfl,Bool.false_eq_true,ite_false]
  rw [←map_add,←map_smul]
  congr 1
  unfold D
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  change (-1/4:ℂ) • ((B*Y-(c:ℂ) • Y)+(Y*B-(c:ℂ) • Y)) =
    ((-1/4:ℝ):ℂ) • (B*Y+Y*B)+((c/2:ℝ):ℂ) • Y
  push_cast
  module

theorem exterior_gibbs_vector_path_hasDerivAt
    (Q : ℝ→Matrix n n ℂ) (hQ : ∀t,(Q t).IsHermitian) (V : Matrix n n ℂ) (s : ℝ)
    (h : HasDerivAt Q V s) :
    HasDerivAt (fun t=>gaussianVectorizeEquiv n (gibbsSqrt (Q t) (hQ t)))
      (exteriorNormalizedGibbsSource (hQ s) V (gaussianVectorizeEquiv n (gibbsSqrt (Q s) (hQ s)))) s := by
  rw [exterior_normalized_source_apply_gibbs]
  let E := (gaussianVectorizeEquiv n).toContinuousLinearEquiv
  let C := E.toContinuousLinearMap.restrictScalars ℝ
  exact C.hasFDerivAt.comp_hasDerivAt s (transportGibbsAmplitude_path_hasDerivAt_screen Q hQ V s h)

end TFIMCKG
