module
public import TFIMCKG.DisorderedSusceptibilityTraceLimit

/-! Exact time/volume dictionary for the external Björnberg–Grimmett
susceptibility theorem. The interval [0,g] has unnormalized Lebesgue
measure; normalizing its period multiplies susceptibility by 1/g. -/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Topology BigOperators Classical Interval

theorem disordered_BG_integral_rescale (g : ℝ) (f : ℝ→ℝ) :
    g*(∫ u in (0:ℝ)..1,f (g*u))=∫ t in (0:ℝ)..g,f t := by
  simpa only [smul_eq_mul,mul_zero,mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) f g)

/-- Match finite volume before taking either limit. A match a.e. in time
suffices, so endpoint conventions for the circle are immaterial. -/
theorem disordered_BG_finite_susceptibility_eq
    (K g : ℝ) (R : ℕ) (F : Site (2*R+1)→ℝ→ℝ)
    (hF : ∀ y,∀ᵐ u ∂volume,u∈Set.uIoc (0:ℝ) 1 →
      tfimCriticalTraceCorrelation (2*R+1) .free K g (criticalBoxCenter R) y u=F y (g*u)) :
    (∑ y,∫ t in (0:ℝ)..g,F y t)=g*disorderedCenteredTimeSusceptibility K g R := by
  unfold disorderedCenteredTimeSusceptibility criticalTimeSusceptibility
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have he : criticalTimeMean (2*R+1) .free K g (criticalBoxCenter R) y=
      ∫ u in (0:ℝ)..1,F y (g*u) := by
    unfold criticalTimeMean
    apply intervalIntegral.integral_congr_ae
    exact hF y
  rw [he,disordered_BG_integral_rescale g (F y)]

/-- Equation (6.8) supplies a convergent real sequence of unnormalized
finite Marked correlations in the strict subcritical regime. The
following gate needs no separately supplied infinite observable
convergence or spatial decay. -/
theorem disordered_BG_finite_susceptibility_of_limit
    (K g B : ℝ) (hK : 0≤K) (hg : 0<g)
    (F : (R : ℕ)→Site (2*R+1)→ℝ→ℝ)
    (hF : ∀ R y,∀ᵐ u ∂volume,u∈Set.uIoc (0:ℝ) 1 →
      tfimCriticalTraceCorrelation (2*R+1) .free K g (criticalBoxCenter R) y u=F R y (g*u))
    (hLim : Tendsto (fun R=>∑ y,∫ t in (0:ℝ)..g,F R y t) atTop (𝓝 B)) :
    DisorderedInfiniteSusceptibilityFinite K g := by
  have ht : Tendsto (fun R=>g*disorderedCenteredTimeSusceptibility K g R) atTop (𝓝 B) :=
    hLim.congr fun R=>disordered_BG_finite_susceptibility_eq K g R (F R) (hF R)
  have hu : Tendsto (disorderedCenteredTimeSusceptibility K g) atTop (𝓝 (g⁻¹*B)) :=
    (ht.const_mul g⁻¹).congr fun R=>by rw [←mul_assoc,inv_mul_cancel₀ hg.ne',one_mul]
  refine ⟨g⁻¹*B,?_⟩
  rintro _ ⟨R,rfl⟩
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hu
    ((eventually_ge_atTop R).mono fun _ hS=>
      disorderedCenteredTimeSusceptibility_mono K g hK hg hS)

/-- The Lean finite-volume limit and BG's infinite-volume limit are
identical after rescaling, not merely comparable up to constants. -/
theorem disordered_BG_infinite_susceptibility_eq
    (K g B : ℝ) (hK : 0≤K) (hg : 0<g)
    (F : (R : ℕ)→Site (2*R+1)→ℝ→ℝ)
    (hF : ∀ R y,∀ᵐ u ∂volume,u∈Set.uIoc (0:ℝ) 1 →
      tfimCriticalTraceCorrelation (2*R+1) .free K g (criticalBoxCenter R) y u=F R y (g*u))
    (hLim : Tendsto (fun R=>∑ y,∫ t in (0:ℝ)..g,F R y t) atTop (𝓝 B)) :
    B=g*disorderedInfiniteTimeSusceptibility K g := by
  have hf := disordered_BG_finite_susceptibility_of_limit K g B hK hg F hF hLim
  exact tendsto_nhds_unique
    (hLim.congr fun R=>disordered_BG_finite_susceptibility_eq K g R (F R) (hF R))
    ((disorderedCenteredTimeSusceptibility_tendsto K g hK hg hf).const_mul g)

end TFIMCKG
