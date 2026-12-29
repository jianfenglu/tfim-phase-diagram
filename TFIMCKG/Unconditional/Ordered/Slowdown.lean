module
public import TFIMCKG.Unconditional.Ordered.Physical
public import TFIMCKG.Unconditional.GHS.Finite
public import TFIMCKG.Unconditional.Agreement.Limits
public import TFIMCKG.Unconditional.Upper.Uniqueness
public import TFIMCKG.Unconditional.Unique.UpperPair

/-! # Ordered slowdown in the square

The two indexed limits agree away from the countable exceptional set.
At every eligible intermediate coupling the common law therefore gives
the moving pair limit and simultaneous uniqueness. The terminal theorem
uses precisely those laws to transfer the positive density. -/

@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory
open scoped NNReal

/-- Both square boundary conditions in the strictly ordered region. -/
theorem tfim_ordered_slowdown (K g : ℝ) (hg : 0 < g)
    (hOrdered : tfimThermalCriticalCoupling g < K) :
    OrderedGaussianExponentialSlowdown .periodic K g ∧
      OrderedGaussianExponentialSlowdown .free K g := by
  let G : ℝ≥0 := ⟨g,hg.le⟩
  obtain ⟨B,M,m,hFields,hPlus,hOrder⟩ := Ordered.registrations G hg
  obtain ⟨S,free,wired,hAgree,hLimits⟩ := orderedBGNativeDyadicCountableAgreement G hg
  refine @tfim_CKG_both_exponential_from_BG_native_nonexceptional_shell
    Ordered.centered Ordered.hard Ordered.single K G hg hOrdered B M m
    hFields hPlus hOrder S free wired hAgree ?_ finiteIsingGHS
  intro v hcv _ hv hgood
  have hc : 0 ≤ tfimThermalCriticalCoupling g :=
    le_csInf (tfim_thermalOrderedSet_nonempty g hg.le) (fun _ h => h.1)
  have hv' : 0 < v := hc.trans_lt hcv
  let ρ := orderedBGRawRatio g v
  have hρ : 0 ≤ ρ := div_nonneg (mul_nonneg (by norm_num) hv) hg.le
  have he : free ρ = wired ρ := ProbabilityMeasure.toMeasure_injective (hAgree.agreement ρ hρ hgood)
  obtain ⟨hF,hW⟩ := hLimits v hv
  refine ⟨hF,hW,?_⟩
  have hw : OrderedBGWiredDyadicPhysicalInput v hv g hg (free ρ) := he.symm ▸ hW
  exact Upper.uniqueness_of_inputs v g hv' hg (free ρ) hF hw
    (Unique.upperPair_tendsto v g hv' hg (free ρ) hF hw)

end TFIMCKG
