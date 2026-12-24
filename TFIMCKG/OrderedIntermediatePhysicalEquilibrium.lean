module
public import TFIMCKG.OrderedIntermediateCenteredSeed
public import TFIMCKG.OrderedLowThreshold

/-! From positive phase bounds to one common calibrated threshold.
The remaining ingredients are the physical finite-volume plus domination,
convergence of axial free Born correlations, and the independently
assembled whole-line response limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

/-- A genuinely un-tilted static input: convergence of the local
two-point function in growing centered boxes, with a common lower bound
on its infinite-volume limit. No arm or finite-size rate is assumed. -/
def OrderedAxialBornLimitLower (v g q : ℝ) : Prop :=
  ∀ r≥1, ∃ c≥q, Tendsto
    (fun N : ℕ => criticalBornCorrelation (2*(r+N)+1) .free v g
      (criticalBoxCenter (r+N))
      (orderedCenteredAxialTarget (r+N) r (Nat.le_add_right r N))) atTop (𝓝 c)

theorem orderedCenteredBornTwoPoint_of_axial_limit {v g q m : ℝ}
    (h : OrderedAxialBornLimitLower v g q) (hm : 3*m/4<q) :
    OrderedCenteredBornTwoPointSupplier v g m := by
  intro r hr
  obtain ⟨c,hc,hLim⟩ := h r hr
  obtain ⟨N,hN⟩ := (hLim.eventually_const_lt (hm.trans_le hc)).exists
  exact ⟨r+N,Nat.le_add_right r N,hN⟩

theorem tfim_CKG_both_exponential_from_equilibrium_limits
    (K g u v p q : ℝ) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<g)
    (hp : 0<p) (hq : 0<q)
    (hpin : ∀ n k : ℕ,∀ x∈Set.Icc u v,∀ y (i : ℕ),i≤k+1 →
      p≤rectPinMean n k x g (rectPinColumn n k y i))
    (hLine : ∀ s∈Set.Ioc (0:ℝ) v,
      Tendsto (fun R => orderedCanonicalLineResponse R v g s) atTop (𝓝 0))
    (hAxial : OrderedAxialBornLimitLower v g q) :
    OrderedGaussianExponentialSlowdown .periodic K g ∧
      OrderedGaussianExponentialSlowdown .free K g := by
  let m := orderedLowThreshold p q
  obtain ⟨hm,hmp,hmq,hm₁⟩ := orderedLowThreshold_valid hp hq
  have hC := orderedCanonicalLineIntegral_eventually_calibrated u v g m hu huv hg hm hLine
  obtain ⟨R,hR⟩ := hC.exists
  exact tfim_CKG_both_exponential_from_intermediate_born_twoPoint K g u v m R hu huv hvK hg
    hm hm₁ (fun n k x hx y i hi => hmp.trans_le (hpin n k x hx y i hi))
    ((le_abs_self _).trans hR.le) (orderedCenteredBornTwoPoint_of_axial_limit hAxial hmq)

end TFIMCKG
