module
public import TFIMCKG.TransportExpDerivative
public import TFIMCKG.TransportTemperatureRay

/-! The normalized Gibbs amplitude derivative for general Hamiltonian paths.
The Hamiltonian and its instantaneous derivative need not commute. -/
@[expose] public noncomputable section
namespace TFIMCKG

open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator Interval
variable {n : Type*} [Fintype n] [DecidableEq n]

def transportTraceReal : Matrix n n ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap)

omit [DecidableEq n] in
@[simp] theorem transportTraceReal_apply (M : Matrix n n ℂ) :
    transportTraceReal M = M.trace.re := rfl

theorem transportPartition_path_hasDerivAt (Q : ℝ → Matrix n n ℂ)
    (V : Matrix n n ℂ) (s : ℝ) (h : HasDerivAt Q V s) :
    HasDerivAt (fun t => partitionFunction (Q t)) (-((gibbsWeight (Q s))*V).trace.re) s := by
  let F (u : ℝ) := exp (u • (-Q s)) * (-V) * exp ((1-u) • (-Q s))
  have hF : Continuous F := by
    let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
    dsimp [F]
    fun_prop
  have hd := transportTraceReal.hasFDerivAt.comp_hasDerivAt s
    (transportExp_path_hasDerivAt (fun t => -Q t) (-V) s h.neg)
  change HasDerivAt (fun t => partitionFunction (Q t))
    (transportTraceReal (∫ u in (0:ℝ)..1,F u)) s at hd
  rw [←transportTraceReal.intervalIntegral_comp_comm (hF.intervalIntegrable 0 1)] at hd
  have htrace (u : ℝ) : transportTraceReal (F u) = -((gibbsWeight (Q s))*V).trace.re := by
    rw [transportTraceReal_apply]
    dsimp [F]
    rw [Matrix.trace_mul_comm,←mul_assoc,←Matrix.exp_add_of_commute]
    · rw [←add_smul]
      have he : 1-u+u=(1:ℝ) := by ring
      rw [he,one_smul,mul_neg,Matrix.trace_neg,Complex.neg_re]
      rfl
    · exact ((Commute.refl (-Q s)).smul_left (1-u)).smul_right u
  simpa [htrace] using hd

def transportGibbsUnnormalizedDerivative (Q V : Matrix n n ℂ) : Matrix n n ℂ :=
  ∫ u in (0:ℝ)..1,
    exp (u • ((-1/2:ℝ) • Q)) * ((-1/2:ℝ) • V) * exp ((1-u) • ((-1/2:ℝ) • Q))

theorem transportGibbsAmplitude_path_hasDerivAt [Nonempty n]
    (Q : ℝ → Matrix n n ℂ) (hQ : ∀ t, (Q t).IsHermitian)
    (V : Matrix n n ℂ) (s : ℝ) (h : HasDerivAt Q V s) :
    HasDerivAt (fun t => gibbsSqrt (Q t) (hQ t))
      ((Real.sqrt (partitionFunction (Q s)))⁻¹ • transportGibbsUnnormalizedDerivative (Q s) V +
        (((gibbsState (Q s) (hQ s))*V).trace.re/2) • gibbsSqrt (Q s) (hQ s)) s := by
  let Z (t : ℝ) := partitionFunction (Q t)
  let C (t : ℝ) := (Real.sqrt (Z t))⁻¹
  let F (t : ℝ) := exp ((-1/2:ℝ) • Q t)
  let a := ((gibbsWeight (Q s))*V).trace.re
  have hp : 0 < Z s := partitionFunction_pos _ (hQ s)
  have hC : HasDerivAt C ((a/(2*Z s))*C s) s := by
    have h' := ((transportPartition_path_hasDerivAt Q V s h).sqrt hp.ne').inv
      (Real.sqrt_pos.mpr hp).ne'
    change HasDerivAt C (-((-a)/(2*Real.sqrt (Z s)))/(Real.sqrt (Z s))^2) s at h'
    rw [Real.sq_sqrt hp.le] at h'
    convert h' using 1
    dsimp [C]
    ring
  have hF : HasDerivAt F (transportGibbsUnnormalizedDerivative (Q s) V) s :=
    transportExp_path_hasDerivAt _ _ _ (h.const_smul (-1/2:ℝ))
  have hG : ∀ t, gibbsSqrt (Q t) (hQ t) = C t • F t := by
    intro t
    unfold gibbsSqrt gibbsWeight
    change _ = C t • exp ((-1/2:ℝ) • Q t)
    rw [←neg_smul]
    congr 2
    ring_nf
  have hμ : ((gibbsState (Q s) (hQ s))*V).trace.re = (Z s)⁻¹*a := by
    simp [gibbsState,Z,a,Complex.real_smul]
  rw [show (fun t => gibbsSqrt (Q t) (hQ t)) = (fun t => C t • F t) from funext hG,
    hG,hμ]
  have hα : ((Z s)⁻¹*a/2)*(C s) = (a/(2*Z s))*C s := by ring
  rw [smul_smul,hα]
  change HasDerivAt (C • F)
    (C s • transportGibbsUnnormalizedDerivative (Q s) V +
      ((a/(2*Z s))*C s) • F s) s
  exact hC.smul hF

end TFIMCKG
