module
public import TFIMCKG.ExteriorMixtureEntropy
public import TFIMCKG.GaussianCutOperatorNorm
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! Regularization in square-root energy without a joint-concavity input:
square-root monotonicity controls the displacement, and the Gaussian parent
has norm bounded by an absolute constant per local proposal. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

theorem faithful_sqrt_vector_displacement (ρ r : FaithfulDensityMatrix n) {a : ℝ}
    (ha : 0≤a) (h : a • ρ.matrix≤r.matrix) :
    ‖gaussianVectorizeEquiv n (CFC.sqrt r.matrix-CFC.sqrt ρ.matrix)‖^2≤2*(1-Real.sqrt a) := by
  let Y := CFC.sqrt ρ.matrix
  let Z := CFC.sqrt r.matrix
  have hY₀ : 0≤Y := CFC.sqrt_nonneg _
  have hZ₀ : 0≤Z := CFC.sqrt_nonneg _
  have hY : Yᴴ=Y := (Matrix.nonneg_iff_posSemidef.mp hY₀).isHermitian.eq
  have hZ : Zᴴ=Z := (Matrix.nonneg_iff_posSemidef.mp hZ₀).isHermitian.eq
  have hYY : Y*Y=ρ.matrix := CFC.sqrt_mul_sqrt_self _ ρ.posDef.posSemidef.nonneg
  have hZZ : Z*Z=r.matrix := CFC.sqrt_mul_sqrt_self _ r.posDef.posSemidef.nonneg
  have hsc : CFC.sqrt (a • ρ.matrix)=Real.sqrt a • Y := by
    apply CFC.sqrt_unique _ (smul_nonneg (Real.sqrt_nonneg _) hY₀)
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt ha,hYY]
  have hh := CFC.sqrt_le_sqrt _ _ h
  rw [hsc] at hh
  have ht := matrix_weighted_trace_mono (Matrix.nonneg_iff_posSemidef.mp hY₀) hh
  rw [Matrix.mul_smul,hYY,Matrix.trace_smul,ρ.trace_one,Complex.real_smul,mul_one,Complex.ofReal_re] at ht
  change ‖gaussianVectorizeEquiv n (Z-Y)‖^2≤_
  rw [gaussianVectorize_norm_sq,←Complex.ofReal_re (gaussianHSNormSq (Z-Y)),
    ←trace_conjTranspose_mul_eq_gaussianHSNormSq,Matrix.conjTranspose_sub,hY,hZ,sub_mul,mul_sub,mul_sub,
    hYY,hZZ,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_mul_comm Z Y,
    r.trace_one,ρ.trace_one,Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.one_re]
  change Real.sqrt a ≤ (Y*Z).trace.re at ht
  linarith

theorem positive_form_add_le_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : V→L[ℂ]V) (hp : ∀x,0≤(inner ℂ x (A x)).re) (x y : V) :
    (inner ℂ (x+y) (A (x+y))).re≤2*(inner ℂ x (A x)).re+2*(inner ℂ y (A y)).re := by
  have h := hp (x-y)
  simp only [map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,Complex.add_re,Complex.sub_re] at *
  linarith

theorem gaussianEnergy_regularization [Nonempty n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : ι→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian)
    (hu : ∀j,‖p j‖≤1) (ρ r : FaithfulDensityMatrix n) {δ : ℝ} (hd : 0≤δ) (hd₁ : δ≤1)
    (hm : (1-δ) • ρ.matrix≤r.matrix) :
    let B := ‖(gaussianNormalization : ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2)
    let F := ∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2
    let T := ∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi) * |v|)
    gaussianParentForm Q p (CFC.sqrt r.matrix)≤2*gaussianParentForm Q p (CFC.sqrt ρ.matrix)+
      4*δ*((Fintype.card ι:ℝ)*B^2*F*T) := by
  intro B F T
  let V := gaussianVectorizeEquiv n
  let A := (-gaussianVectorGenerator hQ p).toContinuousLinearMap
  obtain ⟨hAnon,hApos⟩ := gaussianParentOperator_norm_and_pos hQ p hp hu
  have hform (X : Matrix n n ℂ) : (inner ℂ (V X) (A (V X))).re=gaussianParentForm Q p X := by
    change (inner ℂ (gaussianVectorizeEquiv n X) (-(gaussianVectorGenerator hQ p (gaussianVectorizeEquiv n X)))).re=_
    rw [gaussianVectorGenerator_vec,←map_neg,gaussianVectorize_inner,gaussianHSPairing,←gaussianParentForm_eq_neg_doubledGenerator hQ p hp]
  let x := V (CFC.sqrt ρ.matrix)
  let y := V (CFC.sqrt r.matrix-CFC.sqrt ρ.matrix)
  have hx : x+y=V (CFC.sqrt r.matrix) := by dsimp only [x,y];rw [←map_add,add_sub_cancel]
  have h := positive_form_add_le_two A hApos x y
  rw [hx,hform,show (inner ℂ x (A x)).re=gaussianParentForm Q p (CFC.sqrt ρ.matrix) from hform _] at h
  have hsq := faithful_sqrt_vector_displacement ρ r (sub_nonneg.mpr hd₁) hm
  have hs : 1-δ≤Real.sqrt (1-δ) := by
    have h1 : Real.sqrt (1-δ)≤1 := Real.sqrt_le_one.mpr (by linarith)
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hd₁),mul_nonneg (Real.sqrt_nonneg (1-δ)) (sub_nonneg.mpr h1)]
  have hy : ‖y‖^2≤2*δ := hsq.trans (by linarith)
  have hi : (inner ℂ y (A y)).re≤‖A‖*‖y‖^2 := calc
    _≤‖y‖*‖A y‖ := re_inner_le_norm (𝕜:=ℂ) _ _
    _≤‖y‖*(‖A‖*‖y‖) := mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg _)
    _=_ := by ring
  have hi' := hi.trans ((mul_le_mul_of_nonneg_left hy (norm_nonneg A)).trans
    (mul_le_mul_of_nonneg_right hAnon (by positivity : 0≤2*δ)))
  change _≤2*gaussianParentForm Q p (CFC.sqrt ρ.matrix)+4*δ*((Fintype.card ι:ℝ)*B^2*F*T)
  change _≤((Fintype.card ι:ℝ)*B^2*F*T)*(2*δ) at hi'
  linarith only [h,hi']

end TFIMCKG
