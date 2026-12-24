module
public import TFIMCKG.QuantumEntropyPinsker

/-! When a tilted Gibbs state has the prescribed exterior expectation,
the variational objective gap is exactly quantum relative entropy to
that tilted state. Its trace-distance consequence is dimension-free. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Gibbs' three-point identity. The only correction to Pythagoras
is the difference between the two expectations of the actual tilt. -/
theorem relativeEntropy_tilt_three_point (ρ : FaithfulDensityMatrix n) {H V : Matrix n n ℂ}
    (hH : H.IsHermitian) (hV : V.IsHermitian) :
    let σ := gibbsDensity H hH
    let γ := gibbsDensity (H+V) (hH.add hV)
    umegakiEntropy ρ σ-umegakiEntropy γ σ =
      umegakiEntropy ρ γ - ((ρ.matrix-γ.matrix)*V).trace.re := by
  intro σ γ
  have he := umegakiEntropy_gibbsDensity γ (H+V) (hH.add hV)
  change umegakiEntropy γ γ=_ at he
  rw [umegakiEntropy_self] at he
  simp only [mul_add,Matrix.trace_add,Complex.add_re] at he
  rw [umegakiEntropy_gibbsDensity ρ H hH,umegakiEntropy_gibbsDensity γ H hH,
    umegakiEntropy_gibbsDensity ρ (H+V) (hH.add hV),sub_mul,mul_add,
    Matrix.trace_sub,Complex.sub_re,Matrix.trace_add,Complex.add_re]
  linarith

/-- A faithful tilted state matching the exterior marginal minimizes
the free energy among all faithful states with that same exterior data.
Only agreement on its one actual tilt is needed, so this applies to
every affine exterior constraint including ancilla correlations. -/
theorem relativeEntropy_tilt_projection (ρ : FaithfulDensityMatrix n) {H V : Matrix n n ℂ}
    (hH : H.IsHermitian) (hV : V.IsHermitian) :
    let σ := gibbsDensity H hH
    let γ := gibbsDensity (H+V) (hH.add hV)
    ((ρ.matrix-γ.matrix)*V).trace.re=0 →
    umegakiEntropy ρ σ-umegakiEntropy γ σ = umegakiEntropy ρ γ ∧
      (matrixTraceNorm (ρ.matrix-γ.matrix))^2/2 ≤ umegakiEntropy ρ σ-umegakiEntropy γ σ := by
  intro σ γ h
  have he := relativeEntropy_tilt_three_point ρ hH hV
  change umegakiEntropy ρ σ-umegakiEntropy γ σ=umegakiEntropy ρ γ-((ρ.matrix-γ.matrix)*V).trace.re at he
  rw [h,sub_zero] at he
  exact ⟨he,(umegakiEntropy_pinsker ρ γ).trans_eq he.symm⟩

/-- Robust form: approximate exterior expectation matching costs the
actual scalar mismatch, without any global bound on the norm of V. -/
theorem matrixTraceNorm_tilt_le_of_freeEnergy (ρ : FaithfulDensityMatrix n) {H V : Matrix n n ℂ}
    (hH : H.IsHermitian) (hV : V.IsHermitian) {d η : ℝ} :
    let σ := gibbsDensity H hH
    let γ := gibbsDensity (H+V) (hH.add hV)
    umegakiEntropy ρ σ-umegakiEntropy γ σ≤d →
      ((ρ.matrix-γ.matrix)*V).trace.re≤η →
      matrixTraceNorm (ρ.matrix-γ.matrix) ≤ Real.sqrt (2*(d+η)) := by
  intro σ γ hd hm
  have he := relativeEntropy_tilt_three_point ρ hH hV
  change umegakiEntropy ρ σ-umegakiEntropy γ σ=umegakiEntropy ρ γ-((ρ.matrix-γ.matrix)*V).trace.re at he
  exact Real.le_sqrt_of_sq_le (by linarith [umegakiEntropy_pinsker ρ γ])

end TFIMCKG
