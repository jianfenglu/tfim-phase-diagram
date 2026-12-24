module
public import TFIMCKG.DisorderedSusceptibilityLatticeRegistration
public import TFIMCKG.DisorderedSimonSpatialDecay

/-! Weak-local convergence identifies the exact finite-volume susceptibility
with the nonnegative spatial sum of infinite-volume time-integrated pair
correlations. Neither a uniform-in-space convergence hypothesis nor a decay
rate is needed, and the lattice indexing does not duplicate zero. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

def DisorderedIntegratedLocalRegistration (K g : ℝ)
    (w : DisorderedLatticeOffset → ℝ) : Prop :=
  ∀ z,Tendsto (fun R=>disorderedEmbeddedTimeMean K g R z) atTop (𝓝 (w z))

theorem disorderedRegisteredTimeMean_nonneg_and_domination (K g : ℝ)
    (hK : 0≤K) (hg : 0<g) {w : DisorderedLatticeOffset→ℝ}
    (hReg : DisorderedIntegratedLocalRegistration K g w) (R : ℕ) (z : DisorderedLatticeOffset) :
    0≤disorderedEmbeddedTimeMean K g R z ∧ disorderedEmbeddedTimeMean K g R z≤w z := by
  refine ⟨disorderedEmbeddedTimeMean_nonneg K g hK hg R z,?_⟩
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (hReg z) ((eventually_ge_atTop R).mono fun _ hS=>
    disorderedEmbeddedTimeMean_mono K g hK hg z hS)

theorem disorderedRegisteredSusceptibility_finite_iff (K g : ℝ)
    (hK : 0≤K) (hg : 0<g) {w : DisorderedLatticeOffset→ℝ}
    (hReg : DisorderedIntegratedLocalRegistration K g w) :
    DisorderedInfiniteSusceptibilityFinite K g ↔ Summable w := by
  have h0 : 0≤w := fun z=>
    (disorderedRegisteredTimeMean_nonneg_and_domination K g hK hg hReg 0 z).1.trans
      (disorderedRegisteredTimeMean_nonneg_and_domination K g hK hg hReg 0 z).2
  constructor
  · rintro ⟨B,hB⟩
    apply summable_of_sum_le h0 (c:=B)
    intro s
    apply le_of_tendsto (tendsto_finsetSum s fun z _=>hReg z)
    exact Eventually.of_forall fun R=>
      (disorderedSusceptibilityFiniteSum_le K g hK hg R s).trans (hB ⟨R,rfl⟩)
  · intro hS
    refine ⟨∑' z,w z,?_⟩
    rintro _ ⟨R,rfl⟩
    rw [←disorderedSusceptibilityActual_sum_map K g R]
    refine (Finset.sum_le_sum fun z _=>
      (disorderedRegisteredTimeMean_nonneg_and_domination K g hK hg hReg R z).2).trans ?_
    exact hS.sum_le_tsum _ (fun z _=>h0 z)

theorem disorderedRegisteredSusceptibility_eq_tsum (K g : ℝ)
    (hK : 0≤K) (hg : 0<g) {w : DisorderedLatticeOffset→ℝ}
    (hReg : DisorderedIntegratedLocalRegistration K g w) (hS : Summable w) :
    disorderedInfiniteTimeSusceptibility K g=∑' z,w z := by
  have h0 : 0≤w := fun z=>
    (disorderedRegisteredTimeMean_nonneg_and_domination K g hK hg hReg 0 z).1.trans
      (disorderedRegisteredTimeMean_nonneg_and_domination K g hK hg hReg 0 z).2
  have hf := (disorderedRegisteredSusceptibility_finite_iff K g hK hg hReg).mpr hS
  apply le_antisymm
  · unfold disorderedInfiniteTimeSusceptibility
    apply ciSup_le
    intro R
    rw [←disorderedSusceptibilityActual_sum_map K g R]
    refine (Finset.sum_le_sum fun z _=>
      (disorderedRegisteredTimeMean_nonneg_and_domination K g hK hg hReg R z).2).trans ?_
    exact hS.sum_le_tsum _ (fun z _=>h0 z)
  · apply hS.tsum_le_of_sum_le
    intro s
    apply le_of_tendsto (tendsto_finsetSum s fun z _=>hReg z)
    exact Eventually.of_forall fun R=>
      (disorderedSusceptibilityFiniteSum_le K g hK hg R s).trans (le_ciSup hf R)

/-- The standard infinite-volume static statement can be registered at
the level of each fixed integrated pair and its summable nonnegative sum.
There is no hidden comparison with a finite-size or exponential bound. -/
def DisorderedRegisteredSusceptibilitySharpness : Prop :=
  ∀ K g : ℝ,0≤K → 0<g → K<tfimThermalCriticalCoupling g →
    ∃ w : DisorderedLatticeOffset→ℝ,
      DisorderedIntegratedLocalRegistration K g w ∧ Summable w

theorem disorderedSusceptibilitySharpness_of_registration
    (h : DisorderedRegisteredSusceptibilitySharpness) : DisorderedPositiveFieldSusceptibilitySharpness := by
  intro K g hK hg hsub
  obtain ⟨w,hReg,hS⟩ := h K g hK hg hsub
  exact (disorderedRegisteredSusceptibility_finite_iff K g hK hg hReg).mpr hS

end TFIMCKG
