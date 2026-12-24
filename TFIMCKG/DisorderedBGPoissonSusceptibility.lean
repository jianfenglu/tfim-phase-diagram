module
public import TFIMCKG.DisorderedBGSusceptibilityUnits
public import TFIMCKG.DisorderedBGFiniteMarkedLaw

/-! Supply finite registration without an external marked matching
hypothesis. The pure FK law is the literal independent Poisson process
of bridge rate 2K and cut rate g on the unit circle tilted by q=2.
Evaluating it at t/g represents the raw rates (2K/g,1) on the g-circle. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Topology BigOperators Classical Interval

def disorderedBGPoissonPhysicalTimePair (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (R : ℕ) (y : Site (2*R+1)) (t : ℝ) : ℝ :=
  disorderedBGFiniteMarkedPoisson (2*R+1) K g hK hg.le (criticalBoxCenter R) y (t/g)

theorem disorderedBGPoissonPhysicalTimePair_match (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (R : ℕ) (y : Site (2*R+1)) :
    ∀ᵐ u : ℝ ∂volume,u∈Set.uIoc (0:ℝ) 1 →
      tfimCriticalTraceCorrelation (2*R+1) .free K g (criticalBoxCenter R) y u=
        disorderedBGPoissonPhysicalTimePair K g hK hg R y (g*u) := by
  have hn : ∀ᵐ u : ℝ ∂volume,u≠1 := by
    rw [ae_iff]
    simpa only [not_ne_iff,Set.ofPred_eq_eq_singleton] using
      (measure_singleton (1:ℝ) : volume ({1} : Set ℝ)=0)
  filter_upwards [hn] with u hu h
  rw [Set.uIoc_of_le zero_le_one] at h
  have hU : u∈Set.Ico (0:ℝ) 1 := ⟨h.1.le,lt_of_le_of_ne h.2 hu⟩
  unfold disorderedBGPoissonPhysicalTimePair
  have hscale : g*u/g=u := by field_simp [hg.ne']
  rw [hscale]
  exact (disorderedBGFiniteMarkedPoisson_eq_trace (2*R+1) K g hK hg
    (criticalBoxCenter R) y hU).symm

/-- Literature input stated in the literal continuum Poisson law.
Only the limit of centered finite, free and unpinned susceptibilities
is assumed finite; no external marked trace matching is needed. -/
def DisorderedBGPoissonFreeSharpness : Prop :=
  ∀ K g : ℝ,∀ (hK : 0≤K) (hg : 0<g),K<tfimThermalCriticalCoupling g →
    ∃ B : ℝ,Tendsto
      (fun R : ℕ=>∑ y,∫ t in (0:ℝ)..g,disorderedBGPoissonPhysicalTimePair K g hK hg R y t)
      atTop (𝓝 B)

theorem disorderedSusceptibilitySharpness_of_BGPoissonFree
    (h : DisorderedBGPoissonFreeSharpness) : DisorderedPositiveFieldSusceptibilitySharpness := by
  intro K g hK hg hsub
  obtain ⟨B,hLim⟩ := h K g hK hg hsub
  exact disordered_BG_finite_susceptibility_of_limit K g B hK hg
    (disorderedBGPoissonPhysicalTimePair K g hK hg)
    (disorderedBGPoissonPhysicalTimePair_match K g hK hg) hLim

end TFIMCKG
