module

public import TFIMCKG.Unconditional.Correspondence.EntropyTime
public import TFIMCKG.Unconditional.Correspondence.Floor
public import TFIMCKG.NewResults.Providers.K2
public import TFIMCKG.NewResults.Trace.Bound

/-!
# Gap, MLSI and mixing with the exact Gibbs minimum

All clocks below are for the physical square sampler, with the same
positive side length and the same extensive time normalization.
-/

public section
namespace TFIMCKG.Mixing
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

/-- The pointwise gap estimate gives a worst-case time bound at every
positive error up to and including one half. -/
private theorem gap_clock {m δ ε : ℝ} (hm : 0 < m) (hm' : m ≤ 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    let t := δ⁻¹ * (Real.log m⁻¹ / 2 + Real.log (1/(2*ε)))
    0 ≤ t ∧ (1/2 : ℝ) * Real.sqrt m⁻¹ * Real.exp (-δ*t) ≤ ε := by
  intro t
  have hp : 0 < 2 * ε := by positivity
  have ha := Real.log_nonneg ((one_le_inv₀ hm).mpr hm')
  have hb := Real.log_nonneg ((one_le_div hp).mpr (show 2 * ε ≤ 1 by linarith))
  refine ⟨by dsimp only [t]; positivity, ?_⟩
  have hclock : δ*t = Real.log m⁻¹ / 2 - Real.log (2*ε) := by
    dsimp only [t]
    rw [mul_inv_cancel_left₀ hδ.ne', one_div, Real.log_inv (2*ε), sub_eq_add_neg]
  have hroot : Real.sqrt m⁻¹ = Real.exp (Real.log m⁻¹ / 2) := by
    rw [← Real.log_sqrt (by positivity), Real.exp_log (by positivity)]
  rw [hroot, mul_assoc, ← Real.exp_add, neg_mul, hclock,
    show Real.log m⁻¹ / 2 + -(Real.log m⁻¹ / 2 - Real.log (2*ε)) = Real.log (2*ε) by ring,
    Real.exp_log hp]
  ring_nf
  exact le_rfl

/-- Uniform control starting at an arbitrary state, followed by the
exact entropy and trace conversions at the given spectral lower bound. -/
theorem conversions_of_spectral_floor (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L)
    (m : ℝ) (hm : 0 < m) (hm' : m ≤ 1)
    (hf : m • (1 : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) ≤
      (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix) :
    let h := hamiltonian_isHermitian L b K g
    let δ := tfimGaussianKMSGap L b K g
    δ / (2 * (2 + Real.log m⁻¹)) ≤ tfimGaussianOrdinaryMLSI L b K g ∧
    (∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      ρ.PosSemidef → ρ.trace = 1 → ∀ t : ℝ, 0 ≤ t →
        matrixTraceNorm (gaussianStateEvolution h (pauliProposals L) t ρ - gibbsState _ h) / 2 ≤
          (1/2 : ℝ) * Real.sqrt m⁻¹ * Real.exp (-δ*t)) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      mixingTime L b K g ε ≤ δ⁻¹ * (Real.log m⁻¹ / 2 + Real.log (1/(2*ε))) := by
  intro h δ
  have hgap := tfimGaussianKMSGap_characterization L b K g hL
  have hbound (ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ)
      (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (t : ℝ) (ht : 0 ≤ t) :=
    gaussian_trace_decay_of_rayleigh h (pauliProposals L) (pauliProposals_isHermitian L)
      δ hgap.2.2.1 hm hf t ht ρ hρ htr
  refine ⟨(tfimGaussianOrdinaryMLSI_characterization L b K g hL).1.2
    (tfim_mlsi_of_kms_gap_proof L b K g hL m hm hf), hbound, ?_⟩
  intro ε hε hε'
  obtain ⟨ht,hclock⟩ := gap_clock hm hm' hgap.1 hε hε'
  exact upper ht (fun ρ hρ htr => (hbound ρ hρ htr _ ht).trans hclock)

/-- The denominator uses the smallest eigenvalue of the actual Gibbs state.
The infimum is attained. In particular the optimal ordinary MLSI rate
is strictly positive on every positive square, even at zero field. -/
theorem conversions_at_gibbs_minimum (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L) :
    let h := hamiltonian_isHermitian L b K g
    let σ := gibbsDensity _ h
    let m := sInf (Set.range σ.posDef.isHermitian.eigenvalues)
    let δ := tfimGaussianKMSGap L b K g
    let α := tfimGaussianOrdinaryMLSI L b K g
    IsLeast (Set.range σ.posDef.isHermitian.eigenvalues) m ∧ 0 < m ∧ m ≤ 1 ∧
    Real.log m⁻¹ ≤ (L:ℝ)^2 * Real.log 2 + 2 * ‖hamiltonian L b K g‖ ∧
    0 < α ∧ δ / (2 * (2 + Real.log m⁻¹)) ≤ α ∧ α ≤ 2 * δ ∧
    (∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      ρ.PosSemidef → ρ.trace = 1 → ∀ t : ℝ, 0 ≤ t →
        matrixTraceNorm (gaussianStateEvolution h (pauliProposals L) t ρ - σ.matrix) / 2 ≤
          (1/2 : ℝ) * Real.sqrt m⁻¹ * Real.exp (-δ*t)) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      mixingTime L b K g ε ≤ δ⁻¹ * (Real.log m⁻¹ / 2 + Real.log (1/(2*ε))) := by
  intro h σ m δ α
  obtain ⟨u, hu, hu₀, hu₁, hf, _, hlog⟩ := tfim_gibbs_minimum L b K g
  obtain ⟨ha,hd,ht⟩ := conversions_of_spectral_floor L b K g hL u hu₀ hu₁ hf
  have hδ : 0 < δ := (tfimGaussianKMSGap_characterization L b K g hL).1
  have hlog' := Real.log_nonneg ((one_le_inv₀ hu₀).mpr hu₁)
  have hpos : 0 < α := (show 0 < δ / (2 * (2 + Real.log u⁻¹)) by positivity).trans_le ha
  rw [show m = u from hu.csInf_eq]
  exact ⟨hu, hu₀, hu₁, hlog, hpos, ha, optimalMLSI_le L b K g hL, hd, ht⟩

/-- An explicit worst-case clock with the optimum and the exact
operator-norm entropy budget, for all the errors in Proposition 2.7(iv). -/
theorem mixingTime_le_optimal_opNorm (L : ℕ) (b : Boundary) (K g ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (hε' : ε ≤ 1) :
    mixingTime L b K g ε ≤
      (Real.log (1 + ((L:ℝ)^2 * Real.log 2 + 2 * ‖hamiltonian L b K g‖)) +
        2 * Real.log (1/ε)) / tfimGaussianOrdinaryMLSI L b K g :=
  mixingTime_le_of_MLSI L b K g _ _ ε (conversions_at_gibbs_minimum L b K g hL).2.2.2.2.1
    hε hε' (optimalMLSI L b K g hL).1.2 (entropy_le_opNorm L b K g)

/-- A uniform version with the number of bonds bounded by twice the
number of sites. The hypotheses include the single-site case. -/
theorem mixingTime_le_optimal_volume (L : ℕ) (b : Boundary) (K g ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (hε' : ε ≤ 1) :
    mixingTime L b K g ε ≤
      (Real.log (1 + (L:ℝ)^2 * (Real.log 2 + 4 * |K| + 2 * |g|)) +
        2 * Real.log (1/ε)) / tfimGaussianOrdinaryMLSI L b K g :=
  mixingTime_le_of_MLSI L b K g _ _ ε (conversions_at_gibbs_minimum L b K g hL).2.2.2.2.1
    hε hε' (optimalMLSI L b K g hL).1.2 (entropy_le_volume L b K g)

end TFIMCKG.Mixing
