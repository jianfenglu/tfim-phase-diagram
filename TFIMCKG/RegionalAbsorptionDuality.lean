module
public import TFIMCKG.RegionalStateDistance
public import TFIMCKG.QuantumEntropyDPI

/-! A joint-state return estimate only on positive, normalized inputs
implies the nested Heisenberg absorption estimate on arbitrary complex
observables in the exact channel order required by the residual. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Complex
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
variable {n ι κ : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι] [Fintype κ]

omit [Nonempty n] in
private theorem raHermitian (Φ : Matrix n n ℂ →CP Matrix n n ℂ) (hΦ : Φ 1=1)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : (Φ A).IsHermitian := by
  have h := (entropyCanonicalKraus_of_unital_cp Φ hΦ).1 A
  change (Φ A)ᴴ=Φ A
  rw [h,←entropyKraus_star,hA.eq]

/-- Factor two is only for extending from Hermitian to complex tests.
For Hermitian X the sharp constant in the same proof is one. -/
theorem gaussian_nested_absorption_of_state_return {P Q : Matrix n n ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (q : κ→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (hq : ∀i,(q i).IsHermitian)
    {s t ε : ℝ} (hs : 0≤s) (ht : 0≤t) (hε : 0≤ε)
    (hret : ∀ρ : Matrix n n ℂ,ρ.PosSemidef → ρ.trace=1 →
      let ρt := gaussianStateEvolution hQ q t ρ
      matrixTraceNorm (gaussianStateEvolution hP p s ρt-ρt)≤ε) :
    let Φ := gaussianRegionalSemigroupCP hP p hp s hs
    let Ψ := gaussianRegionalSemigroupCP hQ q hq t ht
    (∀X : Matrix n n ℂ, X.IsHermitian → ‖Ψ (Φ X)-Ψ X‖≤ε*‖X‖) ∧
      ∀X : Matrix n n ℂ, ‖Ψ (Φ X)-Ψ X‖≤2*ε*‖X‖ := by
  intro Φ Ψ
  let D : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := Ψ.toLinearMap.comp Φ.toLinearMap-Ψ.toLinearMap
  have h (X : Matrix n n ℂ) (hX : X.IsHermitian) : ‖D X‖ ≤ ε*‖X‖ := by
    have hΦ := gaussianRegionalSemigroupCP_unital hP p hp s hs
    have hΨ := gaussianRegionalSemigroupCP_unital hQ q hq t ht
    have hD : (D X).IsHermitian := (raHermitian Ψ hΨ (raHermitian Φ hΦ hX)).sub (raHermitian Ψ hΨ hX)
    obtain ⟨ρ,hρ,htr,he⟩ := exists_pure_state_abs_trace_eq_opNorm (D X) hD
    rw [←he]
    let ρt := gaussianStateEvolution hQ q t ρ
    have e : (D X*ρ).trace=(X*(gaussianStateEvolution hP p s ρt-ρt)).trace := by
      change ((Ψ (Φ X)-Ψ X)*ρ).trace=_
      rw [sub_mul,Matrix.trace_sub,mul_sub,Matrix.trace_sub]
      have h₁ (A : Matrix n n ℂ) : (Ψ A*ρ).trace=(A*ρt).trace := (gaussianStateEvolution_trace_dual hQ q hq t A ρ).symm
      rw [h₁,h₁,gaussianStateEvolution_trace_dual hP p hp s]
      rfl
    rw [e,mul_comm ε]
    exact (norm_trace_mul_le_opNorm_mul_traceNorm X _).trans (mul_le_mul_of_nonneg_left (hret ρ hρ htr) (norm_nonneg _))
  refine ⟨h,fun X=>?_⟩
  let A := (realPart X : Matrix n n ℂ)
  let B := (imaginaryPart X : Matrix n n ℂ)
  have h₁ : ‖D A‖≤ε*‖X‖ := (h A (realPart X).property).trans (mul_le_mul_of_nonneg_left (realPart.norm_le X) hε)
  have h₂ : ‖D B‖≤ε*‖X‖ := (h B (imaginaryPart X).property).trans (mul_le_mul_of_nonneg_left (imaginaryPart.norm_le X) hε)
  change ‖D X‖≤_
  rw [←show A+Complex.I • B=X from realPart_add_I_smul_imaginaryPart X,map_add,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  exact (add_le_add h₁ h₂).trans_eq (by rw [realPart_add_I_smul_imaginaryPart];ring)

end TFIMCKG
