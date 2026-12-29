module

public import TFIMCKG.Unconditional.Correspondence.Dissipation
public import TFIMCKG.NewResults.Trace.Bonds

/-!
# Exact entropy and gap clocks for the square

Relate the optimal ordinary rate and the gap to the actual worst-case
mixing time. The input entropy cost holds for rank-deficient states too.
-/

public section
namespace TFIMCKG
open Set Filter
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology

/-- The entropy bound with the actual operator norm holds on the closed
set of states, including every zero eigenvalue. -/
theorem exteriorEntropyClosed_gibbs_le_log_card_add_two_norm
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (Q : Matrix n n ℂ)
    (hQ : Q.IsHermitian) (A : Matrix n n ℂ) (hA : A.PosSemidef) (htr : A.trace = 1) :
    exteriorEntropyClosed A (gibbsDensity Q hQ) ≤
      Real.log (Fintype.card n : ℝ) + 2 * ‖Q‖ := by
  let σ := gibbsDensity Q hQ
  apply le_of_tendsto (exterior_entropyClosed_mix_tendsto hA σ)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with u hu hu₁
  let r := exteriorFaithfulApprox A hA htr σ (show 0 < u from hu) hu₁.le
  change exteriorEntropyClosed r.matrix σ ≤ _
  rw [exterior_entropyClosed_faithful]
  exact umegakiEntropy_gibbsDensity_le_log_card_add_two_norm r Q hQ

namespace Mixing

/-- Exact Hilbert-space dimension in the entropy cost. -/
theorem entropy_le_opNorm (L : ℕ) (b : Boundary) (K g : ℝ)
    (ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    exteriorEntropyClosed ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
      (L : ℝ)^2 * Real.log 2 + 2 * ‖hamiltonian L b K g‖ := by
  have h := exteriorEntropyClosed_gibbs_le_log_card_add_two_norm _
    (hamiltonian_isHermitian L b K g) ρ hρ htr
  have hc : Fintype.card (SpinConfig (Site L)) = 2 ^ (L^2) := by
    rw [show Fintype.card (SpinConfig (Site L)) = Fintype.card (Site L → Bool) from rfl,
      Fintype.card_fun, card_site]
    simp
  simpa only [hc, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using h

/-- A bond-count bound independent of the input state and boundary. -/
theorem entropy_le_volume (L : ℕ) (b : Boundary) (K g : ℝ)
    (ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    exteriorEntropyClosed ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
      (L : ℝ)^2 * (Real.log 2 + 4 * |K| + 2 * |g|) := by
  apply (entropy_le_opNorm L b K g ρ hρ htr).trans
  linarith only [norm_hamiltonian_le_two_mul_abs_add_abs L b K g]

/-- The general entropy clock for the actual Pauli sampler. Nonnegativity
of the proposed uniform entropy budget follows from the stationary input. -/
theorem mixingTime_le_of_MLSI (L : ℕ) (b : Boundary) (K g α B ε : ℝ)
    (hα : 0 < α) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hM : ∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
      α * umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
        gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ)
    (hB : ∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
      ρ.PosSemidef → ρ.trace = 1 →
        exteriorEntropyClosed ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤ B) :
    mixingTime L b K g ε ≤ (Real.log (1+B) + 2 * Real.log (1/ε)) / α := by
  let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
  have hu (ρ : FaithfulDensityMatrix (SpinConfig (Site L))) : umegakiEntropy ρ σ ≤ B :=
    (exterior_entropyClosed_faithful ρ σ).symm.trans_le (hB _ ρ.posDef.posSemidef ρ.trace_one)
  have h0 : 0 ≤ B := by simpa only [umegakiEntropy_self] using hu σ
  have ha := Real.log_nonneg (show 1 ≤ 1+B by linarith)
  have hb := Real.log_nonneg ((one_le_div hε).mpr hε')
  have ht : 0 ≤ (Real.log (1+B) + 2 * Real.log (1/ε)) / α := by positivity
  apply upper ht
  intro ρ hρ htr
  exact gaussian_half_trace_le_of_MLSI (hamiltonian_isHermitian L b K g) (pauliProposals L)
    (pauliProposals_isHermitian L) α B ε _ hα h0 hε ht hM hu le_rfl hρ htr

/-- The quarter-error lower bound is for the infimum of the full
worst-case set, which is nonempty at these physical parameters. -/
theorem log_two_div_gap_le_mixingTime (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L)
    (hK : 0 ≤ K) (hg : 0 ≤ g) :
    Real.log 2 / tfimGaussianKMSGap L b K g ≤ mixingTime L b K g (1/4) :=
  lower hL hK hg (by norm_num) (fun t ht hm =>
    tfimGaussianStateEvolution_log_two_div_gap_le_of_half_trace_le_quarter L b K g t hL ht hm)

end Mixing
end TFIMCKG
