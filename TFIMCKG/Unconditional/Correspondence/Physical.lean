module

public import TFIMCKG.Unconditional.All
public import TFIMCKG.Unconditional.Correspondence.Trajectory
public import TFIMCKG.Unconditional.Correspondence.Clock
public import TFIMCKG.Unconditional.Correspondence.Dissipation
public import TFIMCKG.Unconditional.Correspondence.GapForm
public import TFIMCKG.Unconditional.Correspondence.Sampler

/-!
# The square TFIM phase diagram with physical definitions

This entry point imports the five bounds in `TFIMCKG.tfim_mixing_2d`,
the threshold, trace distance and trajectory formulas, and the following
identifications in the `TFIMCKG` namespace.

* `tfimGaussianGenerator_eq_physical` gives the state generator at β = 1.
* `Mixing.normalizedPauli_mixingTime` gives the exact change of clock.
* `tfimGaussianKMSGap_variational` identifies the two Rayleigh quotients.
* `Mixing.optimalMLSI` identifies the optimum for faithful inputs.
* `Mixing.optimalMLSI_exp` identifies the same optimum on all states.
* `Mixing.criticalOptimalBoth` and `Mixing.orderedOptimalBoth` give
  simultaneous bounds on the two optimal rates.
-/
