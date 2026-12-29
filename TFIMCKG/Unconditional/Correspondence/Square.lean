module

public import TFIMCKG.Unconditional.Correspondence.Physical
public import TFIMCKG.Unconditional.Correspondence.Hitting
public import TFIMCKG.Unconditional.Correspondence.Pure

/-!
# Results for the two-dimensional Gaussian CKG sampler

This is the production entry point for the square and both boundaries.
`TFIMCKG.tfim_mixing_2d` gives all five bounds of Theorem 1.1 in dimension
two. The physical definitions are imported through `Physical`.

For the six conversions of Proposition 2.7 in this model see the
following theorems in `TFIMCKG`.

1. `Mixing.optimalMLSI_le`
2. `tfim_pure_slow_mode` and `Mixing.log_two_div_gap_le_mixingTime`
3. `gaussian_MLSI_iff_closedEntropy_decay`
4. `Mixing.mixingTime_le_of_MLSI` and `Mixing.entropy_le_opNorm`
5. `Mixing.conversions_at_gibbs_minimum` and `tfim_gibbs_minimum`
6. `Mixing.conversions_at_gibbs_minimum`

`Mixing.max_distance` and `Mixing.first_mixing_time` show attainment.
`Mixing.times_eq_closed_ray` identifies the whole set of mixing times.
-/
