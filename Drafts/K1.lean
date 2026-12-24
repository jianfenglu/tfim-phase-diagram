module

public import TFIMCKG.NewResults.Providers.K1

public section

open scoped Matrix MatrixOrder ComplexOrder

namespace TFIMCKG

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem tfim_trace_distance_decay (L : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 ≤ g) (hL : 0 < L)
    (t : ℝ) (ht : 0 ≤ t) (ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    matrixTraceNorm (gaussianStateEvolution (hamiltonian_isHermitian L b K g)
      (pauliProposals L) t ρ - (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix) / 2 ≤
      (1 / 2 : ℝ) * Real.exp ((L : ℝ)^2 * (Real.log 2 + 4*K + 2*g) / 2) *
        Real.exp (-tfimGaussianKMSGap L b K g * t) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact TFIMCKG.tfim_trace_distance_decay_proof L b K g hK hg hL t ht ρ hρ htr
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end TFIMCKG
-- FROZEN_ANCHOR_SUFFIX_END
