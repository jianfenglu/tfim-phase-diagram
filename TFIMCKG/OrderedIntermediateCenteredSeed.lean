module
public import TFIMCKG.OrderedIntermediateNative
public import TFIMCKG.OrderedIntermediateOpenNative
public import TFIMCKG.OrderedCenteredSeedFromTwoPoint

/-! A single intermediate two-point seed suffices also for the initial
short-arm comparison at the target. No quantum monotonicity of the
sampler is used: this is a normalized finite FK inequality. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Classical Topology Interval

theorem orderedFKTrotterCoupling_K_le {L M : ℕ} {b : Boundary} {v K g : ℝ}
    (hvK : v≤K) (e : FKTrotterEdge L M b) :
    fkTrotterCoupling v g e≤fkTrotterCoupling K g e := by
  rcases e with e|e
  · exact div_le_div_of_nonneg_right hvK (by positivity)
  · exact le_rfl

theorem orderedCenteredFreeSeed_of_lower_coupling {v K g m : ℝ}
    (hv : 0≤v) (hvK : v≤K) (hg : 0<g)
    (hSeed : OrderedCenteredFreeSeedSupplier v g m) :
    OrderedCenteredFreeSeedSupplier K g m := by
  intro r hr
  obtain ⟨R,hR,h⟩ := hSeed r hr
  refine ⟨R,hR,?_⟩
  filter_upwards [h] with M hM
  unfold orderedReferenceCenteredShortMissing orderedFKShortArmMissing at hM ⊢
  exact (orderedFreeFailure_coupling_antitone _ _ _ _
    (fkTrotterCoupling_nonneg hv hg) (orderedFKTrotterCoupling_K_le hvK) _
    (fun _ _ hOrd hArm => orderedFKRadialArm_mono _ _ _ _ _ hOrd hArm)).trans hM

theorem tfim_CKG_both_exponential_from_intermediate_born_twoPoint
    (K g u v m : ℝ) (rStatic : ℕ) (hu : 0≤u) (huv : u<v) (hvK : v≤K) (hg : 0<g)
    (hm : 0<m) (hm₁ : 3*m/4≤1)
    (hmag : ∀ n k : ℕ,∀ x∈Set.Icc u v,∀ y (i : ℕ),i≤k+1 →
      m<rectPinMean n k x g (rectPinColumn n k y i))
    (hI : (∫ t in (0:ℝ)..v,orderedCanonicalLineResponse rStatic v g t)≤(2*m^2*(v-u))/8)
    (hTwo : OrderedCenteredBornTwoPointSupplier v g m) :
    OrderedGaussianExponentialSlowdown .periodic K g ∧ OrderedGaussianExponentialSlowdown .free K g := by
  have hv : 0≤v := hu.trans huv.le
  have hSeed := orderedCenteredFreeSeed_of_lower_coupling hv hvK hg
    (orderedCenteredFreeSeed_of_born_twoPoint v g m hv hg hTwo)
  exact ⟨tfim_CKG_periodic_exponential_from_intermediate K g u v m rStatic hu huv hvK
    hg hm hm₁ hmag hI hSeed,
    tfim_CKG_open_exponential_from_intermediate K g u v m rStatic hu huv hvK
    hg hm hm₁ hmag hI hSeed⟩

end TFIMCKG
