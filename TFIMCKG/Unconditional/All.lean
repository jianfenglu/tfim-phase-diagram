module

public import TFIMCKG.Unconditional.Correspondence.Definitions
public import TFIMCKG.Unconditional.Correspondence.Rates
public import TFIMCKG.Unconditional.Correspondence.RightRods
public import TFIMCKG.Unconditional.Correspondence.RodL2

/-!
# Gaussian CKG mixing for the square TFIM

* `TFIMCKG.tfim_mixing_2d` gives the five bounds.
* `TFIMCKG.Mixing.mixingTime_eq_schatten` expands the worst-case time in terms
  of the ordinary positive square root on all input density matrices.
* `TFIMCKG.Mixing.criticalCoupling_eq_limits` expands the thermal threshold.
* `TFIMCKG.Mixing.criticalRates` and `TFIMCKG.Mixing.exponentialRates` give
  the detailed clocks together with the gap and entropy bounds.
* `TFIMCKG.rodHeatBathGap_eq_sInf_memLp` identifies the Rayleigh formula on L².
* `TFIMCKG.rodMarkedMeasure_map_rightRead` gives the right-continuous law.

Every imported module is a production source.
-/
