module
public import TFIMCKG.QuantumEntropyDPI
public import TFIMCKG.PhysicalSemigroupTraceDual
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Quantum Pinsker in the very same dual trace norm as the state
evolution. The variational resolvent admits a short direct proof using
a single matrix test for each operator-norm-one observable. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem epTwoSided (ρ σ T : Matrix n n ℂ) (u : ℝ) :
    entropyMatrixTest ρ σ u T=2*(Tᴴ*(ρ-σ)).trace.re-
      (u*((T*Tᴴ)*ρ).trace.re+(1-u)*((Tᴴ*T)*σ).trace.re) := by
  unfold entropyMatrixTest
  rw [mul_add,Matrix.trace_add,Complex.add_re,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.trace_smul,Matrix.trace_smul,Complex.real_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,Matrix.trace_mul_cycle' Tᴴ ρ T,
    ←Matrix.mul_assoc T Tᴴ ρ,←Matrix.mul_assoc Tᴴ T σ]

private theorem epQuadratic (ρ : FaithfulDensityMatrix n) (T : Matrix n n ℂ) :
    ((Tᴴ*T)*ρ.matrix).trace.re ≤ ‖T‖^2 := by
  have h := norm_trace_mul_le_opNorm_mul_traceNorm (Tᴴ*T) ρ.matrix
  rw [matrixTraceNorm_posSemidef_one ρ.posDef.posSemidef ρ.trace_one,mul_one] at h
  have h' := (Complex.re_le_norm _).trans (h.trans (norm_mul_le ..))
  rw [Matrix.l2_opNorm_conjTranspose,←pow_two] at h'
  exact h'

/-- Pointwise control, stronger than the integrated Pinsker estimate. -/
theorem matrixTraceNorm_sq_le_quantumEntropyResolvent (ρ σ : FaithfulDensityMatrix n)
    {u : ℝ} (hu : u∈Set.Icc 0 1) :
    (matrixTraceNorm (ρ.matrix-σ.matrix))^2 ≤ quantumEntropyResolvent ρ σ u := by
  let B := ρ.matrix-σ.matrix
  let F := ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulRight ℂ B)).toContinuousLinearMap
  let q := quantumEntropyResolvent ρ σ u
  have h0 : 0≤q := by
    have h := (quantumEntropyResolvent_isGreatest ρ σ hu).2 ⟨0,rfl⟩
    simpa only [entropyMatrixTest,Matrix.conjTranspose_zero,zero_mul,Matrix.trace_zero,Complex.zero_re,mul_zero,sub_zero] using h
  have hb : ‖F‖≤Real.sqrt q := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro A hA
    let z := (A*B).trace
    let T := z • Aᴴ
    have hT : ‖T‖=‖z‖ := by simp [T,norm_smul,Matrix.l2_opNorm_conjTranspose,hA]
    have hz : (Tᴴ*B).trace.re=‖z‖^2 := by
      rw [show Tᴴ=star z • A by simp [T], Matrix.smul_mul,Matrix.trace_smul]
      change (star z*z).re=‖z‖^2
      rw [←starRingEnd_apply,Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_re]
    have h₁ := epQuadratic ρ Tᴴ
    rw [Matrix.conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose,hT] at h₁
    have h₂ := epQuadratic σ T
    rw [hT] at h₂
    have hh := (quantumEntropyResolvent_isGreatest ρ σ hu).2 ⟨T,rfl⟩
    rw [epTwoSided] at hh
    change 2*(Tᴴ*B).trace.re - _ ≤ q at hh
    rw [hz] at hh
    have hs : ‖z‖^2 ≤ q := by
      nlinarith only [hh,mul_le_mul_of_nonneg_left h₁ hu.1,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu.2)]
    exact (Real.le_sqrt (norm_nonneg _) h0).mpr hs
  exact ((sq_le_sq₀ (norm_nonneg F) (Real.sqrt_nonneg _)).mpr hb).trans_eq (Real.sq_sqrt h0)

theorem umegakiEntropy_pinsker (ρ σ : FaithfulDensityMatrix n) :
    (matrixTraceNorm (ρ.matrix-σ.matrix))^2/2 ≤ umegakiEntropy ρ σ := by
  let Z := (matrixTraceNorm (ρ.matrix-σ.matrix))^2
  have h0 : ∫u in (0:ℝ)..1,(1-u)*Z = Z/2 := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub (f:=fun _ : ℝ=> (1:ℝ)) (g:=fun x : ℝ => x) intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const,integral_id]
    simp;ring
  rw [umegakiEntropy_as_resolvent,←h0]
  apply intervalIntegral.integral_mono_on zero_le_one (by exact (by fun_prop : Continuous (fun u : ℝ => (1-u)*Z)).intervalIntegrable ..)
    ((ContinuousOn.mul (show ContinuousOn (fun u : ℝ => 1-u) (Set.uIcc 0 1) by fun_prop)
      (quantumEntropyResolvent_continuousOn ρ σ)).intervalIntegrable)
  intro u hu
  exact mul_le_mul_of_nonneg_left (matrixTraceNorm_sq_le_quantumEntropyResolvent ρ σ hu) (sub_nonneg.mpr hu.2)

end TFIMCKG
