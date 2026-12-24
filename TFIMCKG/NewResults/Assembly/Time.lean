module

public import TFIMCKG.GaussianExactGap
public import TFIMCKG.EntropyProduction
import TFIMCKG.NewResults.Providers.K1
import TFIMCKG.NewResults.Providers.K2
import TFIMCKG.NewResults.Trace.Floor
import TFIMCKG.EntropyKlein

/-! Rate conversion used by both Appendix L.4 and Appendix L.5. -/

public section

open scoped Matrix ComplexOrder
namespace TFIMCKG

theorem tfim_production_of_rate_le (L : ℕ) (b : Boundary) (K g r : ℝ)
    (hK : 0 ≤ K) (hg : 0 ≤ g) (hL : 0 < L)
    (hr : r * (2 * (2 + (L : ℝ)^2 * (Real.log 2 + 4*K + 2*g))) ≤
      tfimGaussianKMSGap L b K g)
    (ρ : FaithfulDensityMatrix (SpinConfig (Site L))) :
    r * umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
      gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ := by
  have h := tfim_mlsi_of_kms_gap_proof L b K g hL _ (Real.exp_pos _)
    (tfim_exp_neg_volume_smul_one_le_gibbsDensity L b K g hK hg) ρ
  rw [Real.exp_neg, inv_inv, Real.log_exp] at h
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hr)
    (umegakiEntropy_nonneg _ _)).trans h

theorem tfim_trace_distance_of_clock (L : ℕ) (b : Boundary) (K g ε t : ℝ)
    (hK : 0 ≤ K) (hg : 0 ≤ g) (hL : 0 < L) (hε : 0 < ε) (ht : 0 ≤ t)
    (hclock : (L : ℝ)^2 / 2 * (Real.log 2 + 4*K + 2*g) + Real.log (1 / (2*ε)) ≤
      tfimGaussianKMSGap L b K g * t)
    (ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
      (pauliProposals L) t ρ - (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix) / 2 ≤ ε := by
  apply (tfim_trace_distance_decay_proof L b K g hK hg hL t ht ρ hρ htr).trans
  rw [mul_assoc, ← Real.exp_add]
  rw [one_div, Real.log_inv] at hclock
  have h : Real.exp ((L : ℝ)^2 * (Real.log 2 + 4*K + 2*g) / 2 +
      -tfimGaussianKMSGap L b K g * t) ≤ 2*ε :=
    (Real.le_log_iff_exp_le (by positivity)).mp (by linarith)
  linarith

end TFIMCKG
