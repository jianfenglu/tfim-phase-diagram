module
public import TFIMCKG.ExteriorMixtureEntropy

/-! Removing exterior Hamiltonian terms from the regularization error:
only an operator norm for the interactions touching the interior occurs. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators Kronecker
variable {i o : Type*} [Fintype i] [DecidableEq i] [Nonempty i] [Fintype o] [DecidableEq o] [Nonempty o]

omit [Nonempty i] [Nonempty o] in
theorem exterior_energy_expectation_error (ρ τ : FaithfulDensityMatrix (i×o))
    (hm : exteriorPartialTrace ρ.matrix=exteriorPartialTrace τ.matrix)
    (H : Matrix (i×o) (i×o) ℂ) (V : Matrix o o ℂ) :
    (((ρ.matrix-τ.matrix)*(H+(1:Matrix i i ℂ)⊗ₖV)).trace).re≤2*‖H‖ := by
  have he : ((ρ.matrix-τ.matrix)*((1:Matrix i i ℂ)⊗ₖV)).trace=0 := by
    rw [sub_mul,Matrix.trace_sub,exteriorPartialTrace_trace_pair,exteriorPartialTrace_trace_pair,hm,sub_self]
  have hn (η : FaithfulDensityMatrix (i×o)) : ‖(η.matrix*H).trace‖≤‖H‖ := by
    rw [Matrix.trace_mul_comm]
    have h := norm_trace_mul_le_opNorm_mul_traceNorm H η.matrix
    rwa [matrixTraceNorm_posSemidef_one η.posDef.posSemidef η.trace_one,mul_one] at h
  rw [mul_add,Matrix.trace_add,he,add_zero,sub_mul,Matrix.trace_sub]
  exact (Complex.re_le_norm _).trans <| (norm_sub_le _ _).trans <| (add_le_add (hn ρ) (hn τ)).trans_eq (by ring)

theorem exteriorMixture_entropy_return (ρ : FaithfulDensityMatrix (i×o)) {Q : Matrix (i×o) (i×o) ℂ}
    (hQ : Q.IsHermitian) (V : Matrix o o ℂ) (H : Matrix (i×o) (i×o) ℂ) (hdecomp : Q=H+(1:Matrix i i ℂ)⊗ₖV)
    {δ : ℝ} (hd : 0<δ) (hd₁ : δ<1) :
    let r := exteriorMixture ρ δ hd hd₁.le
    let σ := gibbsDensity Q hQ
    umegakiEntropy ρ σ-umegakiEntropy r σ≤
      -(1-δ)*Real.log (1-δ)-δ*Real.log δ+2*δ*Real.log (Fintype.card i:ℝ)+2*δ*‖H‖ := by
  intro r σ
  have hh := exteriorMixture_entropy_error ρ hQ hd hd₁
  have hk := exterior_energy_expectation_error ρ (exteriorReference ρ) (exteriorPartialTrace_reference ρ).symm H V
  rw [←hdecomp] at hk
  apply hh.trans
  linarith only [mul_le_mul_of_nonneg_left hk hd.le]

end TFIMCKG
