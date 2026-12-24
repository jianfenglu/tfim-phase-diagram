module
public import TFIMCKG.ExteriorRegionalNormalizedLift
public import TFIMCKG.ExteriorLocalEquilibriumPhysical
public import TFIMCKG.GaussianParentGram

/-! The exact Gaussian parent form of a normalized lifted state's square
root agrees with the form before adjoining the idle spectator. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators
variable {n m j : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype m] [DecidableEq m] [Nonempty m] [Fintype j]

theorem exterior_reg_physical_embedding_psd (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    {Y : Matrix n n ℂ} (hY : Y.PosSemidef) : (E Y).PosSemidef := by
  let X := CFC.sqrt Y
  have hx : X.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have h : Xᴴ*X=Y := by rw [hx.eq,CFC.sqrt_mul_sqrt_self _ hY.nonneg]
  have he : (E X)ᴴ*E X=E Y := by
    change star (E X)*E X=E Y
    rw [←map_star,←map_mul]
    exact congrArg E h
  rw [←he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem exterior_reg_lift_sqrt (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    (ρ : FaithfulDensityMatrix n) :
    CFC.sqrt (exteriorRegNormalizedLift E ρ).matrix=
      Real.sqrt ((exteriorRegTraceRatio n m)⁻¹) • E (CFC.sqrt ρ.matrix) := by
  rw [exterior_reg_lift_scaled]
  let c := (exteriorRegTraceRatio n m)⁻¹
  have hc : 0≤c := inv_nonneg.mpr (exterior_reg_trace_ratio_pos (n:=n) (m:=m)).le
  let Y := CFC.sqrt ρ.matrix
  have hY : Y.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)
  refine CFC.sqrt_unique ?_ ((exterior_reg_physical_embedding_psd E hY).smul (Real.sqrt_nonneg c)).nonneg
  change ((Real.sqrt c) • E Y)*((Real.sqrt c) • E Y)=c • E ρ.matrix
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt hc,←map_mul]
  exact congrArg (fun X=>c • E X) (CFC.sqrt_mul_sqrt_self _ ρ.posDef.posSemidef.nonneg)

theorem exterior_reg_embedded_gradient_scaled
    (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ) (hE : Function.Injective E)
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (S Y : Matrix n n ℂ) (v z c : ℝ) :
    gaussianParentGradient (E Q) (E S) v z (c • E Y)=c • E (gaussianParentGradient Q S v z Y) := by
  have hR : E (gaussianRightEndpoint Q S z)=gaussianRightEndpoint (E Q) (E S) z := by
    rw [gaussianRightEndpoint_eq_shift hQ,gaussianRightEndpoint_eq_shift (physicalEmbedding_hermitian E hQ)]
    simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,physicalEmbedding_gaussianJump E hE]
  simp only [gaussianParentGradient,←physicalEmbedding_gaussianJump E hE,←hR,
    ←physicalEmbedding_heisenbergTime E, Matrix.mul_smul,Matrix.smul_mul,←smul_sub,map_sub,map_mul]

theorem exterior_reg_lift_HS_sq (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ)
    (X : Matrix n n ℂ) :
    gaussianHSNormSq (Real.sqrt ((exteriorRegTraceRatio n m)⁻¹) • E X)=gaussianHSNormSq X := by
  let κ := exteriorRegTraceRatio n m
  let r := Real.sqrt κ⁻¹
  have hk : 0<κ := exterior_reg_trace_ratio_pos
  have hr : r*r=κ⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hk.le)
  have htr (A : Matrix n n ℂ) : (E A).trace=(κ:ℂ)*A.trace := by
    rw [physicalEmbedding_trace]
    push_cast [κ,exteriorRegTraceRatio] <;> rfl
  apply Complex.ofReal_injective
  rw [←trace_conjTranspose_mul_eq_gaussianHSNormSq,←trace_conjTranspose_mul_eq_gaussianHSNormSq]
  change ((r • E X)ᴴ*(r • E X)).trace=(Xᴴ*X).trace
  have hs : (r • E X)ᴴ=r • (E X)ᴴ := by
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),Matrix.conjTranspose_smul]
    have h : star (r:ℂ)=(r:ℂ) := Complex.conj_ofReal _
    change (star (r:ℂ)) • (E X)ᴴ=r • (E X)ᴴ
    rw [h]
    rfl
  rw [hs,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hr]
  change (κ⁻¹ • (star (E X)*E X)).trace=_
  rw [←map_star,←map_mul,Matrix.trace_smul,htr,Complex.real_smul,←mul_assoc,
    ←Complex.ofReal_mul,inv_mul_cancel₀ hk.ne',Complex.ofReal_one,one_mul]
  rfl

theorem exterior_reg_lift_parent_exact
    (E : Matrix n n ℂ→⋆ₐ[ℂ]Matrix m m ℂ) (hE : Function.Injective E)
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ) (ρ : FaithfulDensityMatrix n) :
    gaussianParentForm (E Q) (fun i=>E (p i)) (CFC.sqrt (exteriorRegNormalizedLift E ρ).matrix)=
      gaussianParentForm Q p (CFC.sqrt ρ.matrix) := by
  rw [exterior_reg_lift_sqrt]
  unfold gaussianParentForm gaussianParentProposalForm gaussianParentGradientDensity
  simp only [exterior_reg_embedded_gradient_scaled E hE hQ,exterior_reg_lift_HS_sq]

end TFIMCKG
