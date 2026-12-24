module
public import TFIMCKG.DisorderedSusceptibilityRegistration
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual unit-length time-circle readout for the susceptibility
registration. The finite functions are in [0,1], as proved from their
normalized marked FK mesh. Thus only a.e. fixed-mark local convergence is
needed to register the integrated infinite-volume profile. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace MeasureTheory
open scoped Topology BigOperators Classical Interval Matrix Matrix.Norms.Operator

def disorderedEmbeddedTrace (K g : ℝ) (R : ℕ) (z : DisorderedLatticeOffset) (u : ℝ) : ℝ :=
  if hz : disorderedSusceptibilityFits R z then
    tfimCriticalTraceCorrelation (2*R+1) .free K g (criticalBoxCenter R)
      (disorderedSusceptibilitySite R z hz) u
  else 0

theorem disorderedSusceptibilityTrace_mem_unit (L : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0≤K) (hg : 0<g) (x y : Site L) {u : ℝ} (hu : u∈Set.Icc (0:ℝ) 1) :
    tfimCriticalTraceCorrelation L b K g x y u∈Set.Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (disorderedBG_fk_mesh_rightTime_tendsto L b K g hg x y u hu)
    (Eventually.of_forall fun n=>fkCriticalMeshCorrelation_mem_unit L n b K g hK hg x y _)

theorem disorderedSusceptibilityTrace_continuous (L : ℕ) (b : Boundary) (K g : ℝ)
    (x y : Site L) : Continuous (tfimCriticalTraceCorrelation L b K g x y) := by
  let Q := hamiltonian L b K g
  have h₁ : Continuous (fun u : ℝ=>exp ((1-u) • (-Q))) :=
    NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
  have h₂ : Continuous (fun u : ℝ=>exp (u • (-Q))) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact (Complex.continuous_re.comp
    (((h₁.mul continuous_const).mul h₂).mul
      (continuous_const : Continuous (fun _ : ℝ=>pauliZ y))).matrix_trace).div_const
      (partitionFunction Q)

theorem disorderedEmbeddedTrace_continuous (K g : ℝ) (R : ℕ) (z : DisorderedLatticeOffset) :
    Continuous (disorderedEmbeddedTrace K g R z) := by
  by_cases hz : disorderedSusceptibilityFits R z
  · have he : disorderedEmbeddedTrace K g R z=
      tfimCriticalTraceCorrelation (2*R+1) .free K g (criticalBoxCenter R)
        (disorderedSusceptibilitySite R z hz) := by
      funext u
      simp only [disorderedEmbeddedTrace,dite_eq_left hz]
    rw [he]
    exact disorderedSusceptibilityTrace_continuous _ _ _ _ _ _
  · have he : disorderedEmbeddedTrace K g R z=(fun _ : ℝ=>(0:ℝ)) := by
      funext u
      simp only [disorderedEmbeddedTrace,dite_eq_right hz]
    rw [he]
    exact continuous_const

theorem disorderedEmbeddedTrace_mem_unit (K g : ℝ) (hK : 0≤K) (hg : 0<g)
    (R : ℕ) (z : DisorderedLatticeOffset) {u : ℝ} (hu : u∈Set.Icc (0:ℝ) 1) :
    disorderedEmbeddedTrace K g R z u∈Set.Icc (0:ℝ) 1 := by
  unfold disorderedEmbeddedTrace
  split
  · exact disorderedSusceptibilityTrace_mem_unit _ _ _ _ hK hg _ _ hu
  · exact ⟨le_rfl,zero_le_one⟩

theorem disorderedEmbeddedTrace_integral (K g : ℝ) (R : ℕ) (z : DisorderedLatticeOffset) :
    (∫ u in (0:ℝ)..1,disorderedEmbeddedTrace K g R z u)=disorderedEmbeddedTimeMean K g R z := by
  by_cases hz : disorderedSusceptibilityFits R z
  · simp only [disorderedEmbeddedTrace,disorderedEmbeddedTimeMean,dite_eq_left hz,criticalTimeMean]
  · simp only [disorderedEmbeddedTrace,disorderedEmbeddedTimeMean,dite_eq_right hz,intervalIntegral.integral_zero]

/-- The converging observables are the fixed centered signed (not
absolute-valued or pin-biased) correlations. No uniform spatial limit is
requested, and no continuum FK measure needs to be constructed here. -/
def DisorderedLocalTraceRegistration (K g : ℝ)
    (G : DisorderedLatticeOffset→ℝ→ℝ) : Prop :=
  ∀ z,∀ᵐ u ∂volume,u∈Set.Ioc (0:ℝ) 1 →
    Tendsto (fun R=>disorderedEmbeddedTrace K g R z u) atTop (𝓝 (G z u))

theorem disorderedIntegratedLocalRegistration_of_trace (K g : ℝ)
    (hK : 0≤K) (hg : 0<g) {G : DisorderedLatticeOffset→ℝ→ℝ}
    (hReg : DisorderedLocalTraceRegistration K g G) :
    DisorderedIntegratedLocalRegistration K g (fun z=>∫ u in (0:ℝ)..1,G z u) := by
  intro z
  have hI : Set.uIoc (0:ℝ) 1=Set.Ioc (0:ℝ) 1 := Set.uIoc_of_le zero_le_one
  have ht : Tendsto (fun R : ℕ=>∫ u in (0:ℝ)..1,disorderedEmbeddedTrace K g R z u)
      atTop (𝓝 (∫ u in (0:ℝ)..1,G z u)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>(1:ℝ))
    · exact Eventually.of_forall fun R=>(disorderedEmbeddedTrace_continuous K g R z).aestronglyMeasurable
    · refine Eventually.of_forall fun R=>Eventually.of_forall fun u hu=>?_
      rw [hI] at hu
      have h := disorderedEmbeddedTrace_mem_unit K g hK hg R z ⟨hu.1.le,hu.2⟩
      rw [Real.norm_of_nonneg h.1]
      exact h.2
    · exact intervalIntegrable_const
    · simpa only [hI] using hReg z
  exact ht.congr fun R=>disorderedEmbeddedTrace_integral K g R z

/-- Named external input at the standard infinite-volume worldline
observable level, measured on the unit circle. -/
def DisorderedWorldlineSusceptibilitySharpness : Prop :=
  ∀ K g : ℝ,0≤K → 0<g → K<tfimThermalCriticalCoupling g →
    ∃ G : DisorderedLatticeOffset→ℝ→ℝ,
      DisorderedLocalTraceRegistration K g G ∧
      Summable (fun z=>∫ u in (0:ℝ)..1,G z u)

theorem disorderedSusceptibilitySharpness_of_worldline_registration
    (h : DisorderedWorldlineSusceptibilitySharpness) :
    DisorderedPositiveFieldSusceptibilitySharpness := by
  apply disorderedSusceptibilitySharpness_of_registration
  intro K g hK hg hsub
  obtain ⟨G,hReg,hS⟩ := h K g hK hg hsub
  exact ⟨_,disorderedIntegratedLocalRegistration_of_trace K g hK hg hReg,hS⟩

end TFIMCKG
