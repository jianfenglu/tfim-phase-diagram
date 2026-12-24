module
public import TFIMCKG.QuantumEntropyPinsker
public import TFIMCKG.RegionalEntropyWindow
public import TFIMCKG.FaithfulAbsorptionReduction
/-! Ordinary MLSI from time zero controls worst-case trace mixing for the
physical Gaussian state evolution, including pure states.  Approximation
uses a faithful stationary admixture, never a uniform floor on the input. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix BigOperators ComplexOrder Matrix.Norms.L2Operator
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι]



theorem gaussian_MLSI_trace_mixing_all_inputs {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (α B t : ℝ) (_hB : 0≤B) (ht : 0≤t)
    (hM : ∀η : FaithfulDensityMatrix n,α*umegakiEntropy η (gibbsDensity Q hQ)≤gaussianEntropyProduction hQ p η)
    (hcost : ∀η : FaithfulDensityMatrix n,umegakiEntropy η (gibbsDensity Q hQ)≤B)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace=1) :
    matrixTraceNorm (gaussianStateEvolution hQ p t ρ-gibbsState Q hQ) ≤
      Real.sqrt (2*(Real.exp (-α*t)*B)) := by
  let σ:=gibbsDensity Q hQ
  let T:=gaussianStateEvolution hQ p t
  let Z:= T - (Matrix.traceLinearMap n ℂ ℂ).smulRight σ.matrix
  have hz : Z σ.matrix=0 := by
    change gaussianStateEvolution hQ p t (gibbsState Q hQ)-(gibbsState Q hQ).trace • gibbsState Q hQ=0
    rw [gaussianStateEvolution_gibbs hQ p hp,gibbsState_trace,one_smul,sub_self]
  have he (η : FaithfulDensityMatrix n) :
      matrixTraceNorm (Z η.matrix) ≤ Real.sqrt (2*(Real.exp (-α*t)*B)) := by
    let γ:=gaussianFaithfulEvolution hQ p hp η
    have hγ : (γ t).matrix=T η.matrix := by
      change gaussianStateEvolution hQ p (max 0 t) η.matrix=_
      rw [max_eq_right ht]
    have hd := gaussian_umegakiEntropy_exp_decay hQ p hM
      (fun x (hx : 0≤x) => gaussianFaithfulEvolution_hasDerivWithinAt hQ p hp η hx) ht
    have hi := (umegakiEntropy_pinsker (γ t) σ).trans (hd.trans (mul_le_mul_of_nonneg_left (hcost (γ 0)) (Real.exp_nonneg _)))
    have hzz : Z η.matrix=(γ t).matrix-σ.matrix := by
      change T η.matrix-η.matrix.trace • σ.matrix=_
      rw [η.trace_one,one_smul,hγ]
    rw [hzz]
    exact Real.le_sqrt_of_sq_le (by linarith only [hi])
  have h:=traceNorm_on_all_states_of_faithful Z σ hz (Real.sqrt_nonneg _) he hρ htr
  change matrixTraceNorm (T ρ-ρ.trace • σ.matrix)≤_ at h
  rwa [htr,one_smul] at h

/-- A dimension/energy-only entropy budget, using the ordinary trace. -/
theorem gaussian_MLSI_trace_mixing_dimension_bound {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (α t : ℝ) (ht : 0≤t)
    (hM : ∀η : FaithfulDensityMatrix n,α*umegakiEntropy η (gibbsDensity Q hQ)≤gaussianEntropyProduction hQ p η)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace=1) :
    matrixTraceNorm (gaussianStateEvolution hQ p t ρ-gibbsState Q hQ) ≤
      Real.sqrt (2*(Real.exp (-α*t)*(Real.log (Fintype.card n:ℝ)+2*‖Q‖))) := by
  have hc : 1≤(Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos (α:=n)
  exact gaussian_MLSI_trace_mixing_all_inputs hQ p hp α _ t
    (add_nonneg (Real.log_nonneg hc) (by positivity)) ht hM
    (fun η => umegakiEntropy_gibbsDensity_le_log_card_add_two_norm η Q hQ) hρ htr

/-- A simultaneous mixing time for every positive normalized input. -/
theorem gaussian_half_trace_le_of_MLSI {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (α B ε t : ℝ)
    (hα : 0<α) (hB : 0≤B) (hε : 0<ε) (ht : 0≤t)
    (hM : ∀η : FaithfulDensityMatrix n,α*umegakiEntropy η (gibbsDensity Q hQ)≤gaussianEntropyProduction hQ p η)
    (hcost : ∀η : FaithfulDensityMatrix n,umegakiEntropy η (gibbsDensity Q hQ)≤B)
    (hclock : (Real.log (1+B)+2*Real.log (1/ε))/α≤t)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace=1) :
    matrixTraceNorm (gaussianStateEvolution hQ p t ρ-gibbsState Q hQ)/2 ≤ ε := by
  have hc := (div_le_iff₀ hα).mp hclock
  have he : Real.exp (Real.log (1+B)+2*Real.log (1/ε))≤Real.exp (α*t) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : 2*Real.log (1/ε) = Real.log (1/ε)+Real.log (1/ε) := by ring
  rw [h2,Real.exp_add,Real.exp_add,Real.exp_log (by linarith),Real.exp_log (by positivity)] at he
  have hpaid : B ≤ (Real.exp (α*t))*ε^2 := by
    have hHe := mul_le_mul_of_nonneg_right he (sq_nonneg ε)
    have hh : (1+B)*(1/ε*(1/ε))*ε^2=1+B := by field_simp
    rw [hh] at hHe
    linarith
  have hbudget : Real.exp (-α*t)*B ≤ ε^2 := by
    rw [neg_mul,Real.exp_neg,←div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _)]
    simpa [mul_comm] using hpaid
  have h:=gaussian_MLSI_trace_mixing_all_inputs hQ p hp α B t hB ht hM hcost hρ htr
  have hz : 0≤2*ε := by positivity
  have hh : Real.sqrt (2*(Real.exp (-α*t)*B)) ≤ 2*ε :=
    (Real.sqrt_le_iff.mpr ⟨hz,by nlinarith [sq_nonneg ε]⟩)
  linarith

end TFIMCKG

