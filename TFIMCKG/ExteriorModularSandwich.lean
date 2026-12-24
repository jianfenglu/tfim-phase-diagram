module
public import TFIMCKG.ExteriorMixtureEnergy
public import TFIMCKG.ExteriorModularMoment

/-! The negative exponential moment of the regularized state modular
difference is controlled solely by the interior dimension and the
regularization parameter. The exterior marginal can be ill conditioned. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker
variable {n i o : Type*} [Fintype n] [DecidableEq n] [Fintype i] [DecidableEq i] [Nonempty i]
    [Fintype o] [DecidableEq o] [Nonempty o]

theorem exteriorReference_contraction (ρ : FaithfulDensityMatrix (i×o))
    (X : Matrix i i ℂ) (hX : ‖X‖≤1) :
    let A := physicalIdleEmbedding (m:=o) X
    A*(exteriorReference ρ).matrix*Aᴴ≤(exteriorReference ρ).matrix := by
  intro A
  have hXX : X*Xᴴ≤(1:Matrix i i ℂ) := by
    have hps : (X*Xᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose X
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ hps.nonneg).mp
    rw [←Matrix.star_eq_conjTranspose,CStarRing.norm_self_mul_star]
    nlinarith only [hX,norm_nonneg X,mul_nonneg (sub_nonneg.mpr hX) (norm_nonneg X)]
  let M := exteriorPartialTrace ρ.matrix
  have hK : (X*Xᴴ)⊗ₖ M ≤ (1:Matrix i i ℂ)⊗ₖ M := by
    apply sub_nonneg.mp
    have he : ((1:Matrix i i ℂ)⊗ₖ M)-(X*Xᴴ)⊗ₖ M=((1:Matrix i i ℂ)-X*Xᴴ)⊗ₖ M := by
      ext j k
      simp [Matrix.kronecker_apply, sub_mul]
    rw [he]
    exact ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hXX)).kronecker (exteriorPartialTrace_posDef ρ.posDef).posSemidef).nonneg
  have hid : A*(exteriorReference ρ).matrix*Aᴴ=(Fintype.card i:ℝ)⁻¹ • ((X*Xᴴ)⊗ₖ M) := by
    change (X⊗ₖ(1:Matrix o o ℂ))*((Fintype.card i:ℝ)⁻¹ • ((1:Matrix i i ℂ)⊗ₖ M))*(X⊗ₖ(1:Matrix o o ℂ))ᴴ=_
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,mul_one,one_mul,mul_one]
  rw [hid]
  exact smul_le_smul_of_nonneg_left hK (by positivity)

theorem exteriorMixture_contraction_domination (ρ : FaithfulDensityMatrix (i×o))
    {δ : ℝ} (hd : 0<δ) (hd₁ : δ≤1) (X : Matrix i i ℂ) (hX : ‖X‖≤1) :
    let r := exteriorMixture ρ δ hd hd₁
    let A := physicalIdleEmbedding (m:=o) X
    A*r.matrix*Aᴴ≤((Fintype.card i:ℝ)^2/δ) • r.matrix := by
  intro r A
  let s := exteriorReference ρ
  let d := (Fintype.card i:ℝ)
  obtain ⟨_,hl,hu,_⟩ := exteriorMixture_sandwich ρ δ hd hd₁
  have h1 : A*r.matrix*Aᴴ≤d^2 • (A*s.matrix*Aᴴ) := by
    have hv := star_left_conjugate_le_conjugate hu Aᴴ
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,Matrix.mul_smul,Matrix.smul_mul] using hv
  have h2 : d^2 • (A*s.matrix*Aᴴ)≤d^2 • s.matrix :=
    smul_le_smul_of_nonneg_left (exteriorReference_contraction ρ X hX) (sq_nonneg d)
  have h3 : d^2 • s.matrix ≤ (d^2/δ) • r.matrix := by
    have hv := smul_le_smul_of_nonneg_left hl (div_nonneg (sq_nonneg d) hd.le)
    rwa [smul_smul,div_mul_cancel₀ _ hd.ne'] at hv
  exact h1.trans (h2.trans h3)

theorem faithful_modular_inverse_hs_bound (r : FaithfulDensityMatrix n)
    (A Z : Matrix n n ℂ) (hZ : Z.IsHermitian) (hZY : Z*CFC.sqrt r.matrix=1)
    {M : ℝ} (hM : 0≤M) (hA : A*r.matrix*Aᴴ≤M • r.matrix) :
    cutHSNorm (Z*A*r.matrix)^2≤M := by
  let Y := CFC.sqrt r.matrix
  let V := Z*A*Y
  have hY : Yᴴ=Y := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg r.matrix)).isHermitian.eq
  have hYY : Y*Y=r.matrix := CFC.sqrt_mul_sqrt_self _ r.posDef.posSemidef.nonneg
  have hv : V*Vᴴ≤M • (1:Matrix n n ℂ) := by
    have h := star_left_conjugate_le_conjugate hA Z
    simp only [Matrix.star_eq_conjTranspose,hZ.eq,Matrix.mul_smul,Matrix.smul_mul] at h
    have hl : V*Vᴴ=Z*(A*r.matrix*Aᴴ)*Z := by
      dsimp only [V]
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hY,hZ.eq,←hYY]
      noncomm_ring
    change Z*Y=1 at hZY
    have hr : Z*r.matrix*Z=1 := by
      calc
        _=(Z*Y)*(Y*Z) := by rw [←hYY];noncomm_ring
        _=1 := by rw [hZY,show Y*Z=1 by simpa only [Matrix.conjTranspose_mul,hY,hZ.eq,Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose hZY,one_mul]
    rwa [←hl,hr] at h
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap (V*Vᴴ) hM 
    (Matrix.posSemidef_self_mul_conjTranspose V).nonneg).mpr
     (by rwa [Algebra.algebraMap_eq_smul_one] )
  have hc : ‖V‖^2≤M := by
    simpa [←Matrix.star_eq_conjTranspose,CStarRing.norm_self_mul_star,pow_two] using hn
  have hYnorm : cutHSNorm Y=1 := by
    have h : cutHSNorm Y^2=1 := by
      rw [cutHSNorm_sq,←Complex.ofReal_re (gaussianHSNormSq Y),←trace_conjTranspose_mul_eq_gaussianHSNormSq,hY,hYY,r.trace_one,Complex.one_re]
    nlinarith only [h,cutHSNorm_nonneg Y]
  have hh := cutHSNorm_mul_left V Y
  rw [hYnorm,mul_one,show V*Y=Z*A*r.matrix by dsimp only [V]; rw [mul_assoc (Z*A),hYY]] at hh
  exact (pow_le_pow_left₀ (cutHSNorm_nonneg _) hh 2).trans hc

end TFIMCKG
