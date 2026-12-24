module
public import TFIMCKG.ExteriorDifferenceEstimate

/-! Quantitative composition of the same-exterior variational estimate at
the exact finite Gaussian parent energy. The local modular mismatch and the
two short-time remainders are explicit suppliers, not hidden in a final
entropy hypothesis. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker
variable {i o ι : Type*} [Fintype i] [DecidableEq i] [Nonempty i]
    [Fintype o] [DecidableEq o] [Nonempty o] [Fintype ι]

theorem exterior_variational_budget
    (ρ τ : FaithfulDensityMatrix (i×o)) (hτ : exteriorPartialTrace τ.matrix=exteriorPartialTrace ρ.matrix)
    {Q : Matrix (i×o) (i×o) ℂ} (hQ : Q.IsHermitian)
    (H : Matrix (i×o) (i×o) ℂ) (V : Matrix o o ℂ) (hQV : Q=H+(1:Matrix i i ℂ)⊗ₖV)
    (p : ι→Matrix (i×o) (i×o) ℂ) (hp : ∀j,(p j).IsHermitian) (hu : ∀j,‖p j‖≤1)
    {δ t a c u v : ℝ} (hd : 0<δ) (hd₁ : δ<1) (ht : 0<t)
    (ha : 0≤a) (hc : 0≤c) (hu₀ : 0≤u) (hv₀ : 0≤v)
    (U W : Matrix i i ℂ→Matrix (i×o) (i×o) ℂ)
    (hM : let r := exteriorMixture ρ δ hd hd₁.le
      ∀ X : Matrix i i ℂ, ‖X‖≤1 →
      cutHSNorm ((U X-W X)*CFC.sqrt r.matrix)≤
        a+c*Real.sqrt (gaussianParentForm Q p (CFC.sqrt r.matrix)))
    (hU : let r := exteriorMixture ρ δ hd hd₁.le
      ∀ X : Matrix i i ℂ, ‖X‖≤1 → let A := physicalIdleEmbedding X
      cutHSNorm (((U X-A)-(t*Complex.I) • (Q*A-A*Q))*CFC.sqrt r.matrix)≤t^2*u)
    (hW : let r := exteriorMixture ρ δ hd hd₁.le
      ∀ X : Matrix i i ℂ, ‖X‖≤1 → let A := physicalIdleEmbedding X
      let D := matrixLog r.matrix r.posDef
      cutHSNorm (((W X-A)+(t*Complex.I) • (D*A-A*D))*CFC.sqrt r.matrix)≤t^2*v) :
    let N := (Fintype.card ι:ℝ) * (‖(gaussianNormalization : ℂ)‖ * ∫ t : ℝ, Real.exp (-t^2))^2 *
      (∫ z : ℝ, gaussianWeight z * (1 + Real.exp (z / 2 + 1 / 4))^2) *
      (∫ v : ℝ, 2 * Real.exp (-(2 * Real.pi) * |v|))
    let E := gaussianParentForm Q p (CFC.sqrt ρ.matrix)
    let d := (Fintype.card i:ℝ)
    umegakiEntropy ρ (gibbsDensity Q hQ)-umegakiEntropy τ (gibbsDensity Q hQ)≤
      (-(1-δ)*Real.log (1-δ)-δ*Real.log δ+2*δ*Real.log d+2*δ*‖H‖) +
      (1+d)*(2*d^2*((a+c*Real.sqrt (2*E+4*δ*N))/t+t*(u+v))) := by
  intro N E d
  let r := exteriorMixture ρ δ hd hd₁.le
  let D := matrixLog r.matrix r.posDef
  let Y := CFC.sqrt r.matrix
  obtain ⟨hm,_,_,_⟩ := exteriorMixture_sandwich ρ δ hd hd₁.le
  have hdom : (1-δ) • ρ.matrix≤r.matrix :=
    le_add_of_nonneg_right (smul_nonneg hd.le (exteriorReference ρ).posDef.posSemidef.nonneg)
  have hreg : gaussianParentForm Q p Y≤2*E+4*δ*N :=
    gaussianEnergy_regularization hQ p hp hu ρ r hd.le hd₁.le hdom
  let b := (a+c*Real.sqrt (2*E+4*δ*N))/t+t*(u+v)
  have hcomm (X : Matrix i i ℂ) (hX : ‖X‖≤1) :
      cutHSNorm (((D+Q)*physicalIdleEmbedding X-physicalIdleEmbedding X*(D+Q))*Y)≤b := by
    have hMM := (hM X hX).trans <| add_le_add_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hreg) hc) a
    exact exterior_commutator_le_finite_difference Q D (physicalIdleEmbedding X) (U X) (W X) Y ht
      hMM (hU X hX) (hW X hX)
  have hb : 0≤b := by positivity
  have hf := gibbs_deficit_le_interior_commutator r τ hQ (hτ.trans hm.symm) hb hcomm
  have hr := exteriorMixture_entropy_return ρ hQ V H hQV hd hd₁
  let s := gibbsDensity Q hQ
  let R := -(1-δ)*Real.log (1-δ)-δ*Real.log δ+2*δ*Real.log d+2*δ*‖H‖
  change umegakiEntropy ρ s-umegakiEntropy τ s≤R+(1+d)*(2*d^2*b)
  calc
    _=(umegakiEntropy ρ s-umegakiEntropy r s)+(umegakiEntropy r s-umegakiEntropy τ s) := by ring
    _≤_ := add_le_add hr hf

end TFIMCKG
