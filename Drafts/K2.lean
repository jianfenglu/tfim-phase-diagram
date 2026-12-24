module

public import TFIMCKG.NewResults.Providers.K2

public section

open scoped Matrix MatrixOrder ComplexOrder

namespace TFIMCKG

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem tfim_mlsi_of_kms_gap (L : ℕ) (b : Boundary) (K g : ℝ) (hL : 0 < L)
    (m : ℝ) (hm : 0 < m)
    (hfloor : m • (1 : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ) ≤
      (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix)
    (ρ : FaithfulDensityMatrix (SpinConfig (Site L))) :
    tfimGaussianKMSGap L b K g / (2 * (2 + Real.log m⁻¹)) *
      umegakiEntropy ρ (gibbsDensity _ (hamiltonian_isHermitian L b K g)) ≤
        gaussianEntropyProduction (hamiltonian_isHermitian L b K g) (pauliProposals L) ρ :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact TFIMCKG.tfim_mlsi_of_kms_gap_proof L b K g hL m hm hfloor ρ
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end TFIMCKG
-- FROZEN_ANCHOR_SUFFIX_END
