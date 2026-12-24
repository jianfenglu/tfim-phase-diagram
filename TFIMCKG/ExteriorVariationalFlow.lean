module
public import TFIMCKG.ExteriorActualModularTaylor
public import TFIMCKG.ExteriorHamiltonianTaylor
public import TFIMCKG.ExteriorVariationalBudget

/-! The exact faithful-state variational estimate with both short-time
remainders discharged: the only analytic input still needed here is
the small-energy modular mismatch (4.4) for the actual physical flow. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker
variable {n i o ι : Type*} [Fintype n] [DecidableEq n] [Fintype i] [DecidableEq i] [Nonempty i]
    [Fintype o] [DecidableEq o] [Nonempty o] [Fintype ι]

theorem exterior_faithful_sqrt_hs (r : FaithfulDensityMatrix n) :
    cutHSNorm (CFC.sqrt r.matrix)=1 := by
  have hC : (CFC.sqrt r.matrix)ᴴ=CFC.sqrt r.matrix :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg r.matrix)).isHermitian.eq
  have h : cutHSNorm (CFC.sqrt r.matrix)^2=1 := by
    rw [cutHSNorm_sq,←Complex.ofReal_re (gaussianHSNormSq _),←trace_conjTranspose_mul_eq_gaussianHSNormSq,
      hC,CFC.sqrt_mul_sqrt_self _ r.posDef.posSemidef.nonneg,r.trace_one,Complex.one_re]
  nlinarith only [h,cutHSNorm_nonneg (CFC.sqrt r.matrix)]

theorem exterior_variational_flow
    (ρ τ : FaithfulDensityMatrix (i×o)) (hτ : exteriorPartialTrace τ.matrix=exteriorPartialTrace ρ.matrix)
    {Q : Matrix (i×o) (i×o) ℂ} (hQ : Q.IsHermitian)
    (H : Matrix (i×o) (i×o) ℂ) (V : Matrix o o ℂ) (hQV : Q=H+(1:Matrix i i ℂ)⊗ₖV)
    (p : ι→Matrix (i×o) (i×o) ℂ) (hp : ∀j,(p j).IsHermitian) (hu : ∀j,‖p j‖≤1)
    {δ t a c u : ℝ} (hd : 0<δ) (hd₁ : δ<1) (ht : 0<t)
    (ha : 0≤a) (hc : 0≤c) (hu₀ : 0≤u)
    (hdouble : ∀ X : Matrix i i ℂ, ‖X‖≤1 → let A := physicalIdleEmbedding (m:=o) X
      ‖Q*(Q*A-A*Q)-(Q*A-A*Q)*Q‖≤u)
    (hM : let r := exteriorMixture ρ δ hd hd₁.le
      let D := matrixLog r.matrix r.posDef
      ∀ X : Matrix i i ℂ, ‖X‖≤1 → let A := physicalIdleEmbedding (m:=o) X
      cutHSNorm ((heisenbergTime Q A t-heisenbergTime D A (-t))*CFC.sqrt r.matrix)≤
        a+c*Real.sqrt (gaussianParentForm Q p (CFC.sqrt r.matrix))) :
    let N := (Fintype.card ι:ℝ) * (‖(gaussianNormalization : ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2))^2 *
      (∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2) *
      (∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi) * |v|))
    let E := gaussianParentForm Q p (CFC.sqrt ρ.matrix)
    let d := (Fintype.card i:ℝ)
    let v := 2*Real.sqrt (16*(Real.log (2+d^2/δ))^4+384)
    umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)≤
      (-(1-δ)*Real.log (1-δ)-δ*Real.log δ+2*δ*Real.log d+2*δ*‖H‖) +
      (1+d)*(2*d^2*((a+c*Real.sqrt (2*E+4*δ*N))/t+t*(u+v))) := by
  intro N E d v
  let r := exteriorMixture ρ δ hd hd₁.le
  let D := matrixLog r.matrix r.posDef
  let U (X : Matrix i i ℂ) := heisenbergTime Q (physicalIdleEmbedding (m:=o) X) t
  let W (X : Matrix i i ℂ) := heisenbergTime D (physicalIdleEmbedding (m:=o) X) (-t)
  apply exterior_variational_budget ρ τ hτ hQ H V hQV p hp hu hd hd₁ ht ha hc hu₀ (by positivity : 0≤v)
    U W hM
  · intro r' X hX A
    have hR := cutHSNorm_mul_left ((U X-A)-(t*Complex.I) • (Q*A-A*Q)) (CFC.sqrt r.matrix)
    rw [exterior_faithful_sqrt_hs,mul_one] at hR
    exact hR.trans ((exterior_heisenberg_taylor_norm hQ A ht.le).trans
      (mul_le_mul_of_nonneg_left (hdouble X hX) (sq_nonneg t)))
  · intro r' X hX A D
    exact exteriorMixture_modular_Taylor ρ hd hd₁.le X hX t

end TFIMCKG
