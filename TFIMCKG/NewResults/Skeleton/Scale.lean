module

public import TFIMCKG.NewResults.Skeleton.Critical
public import TFIMCKG.NewResults.Aspect.Moment
public import TFIMCKG.NewResults.Aspect.Bins

/-!
# Moments and a common bin for two independent skeletons

Appendix J.2.2, L4894–4897. The mass for two independent draws in the
same chosen bin is the square of its one-draw mass. The choice can
depend on all three integers, including the mesh.
-/

public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

theorem critical_skeleton_moment_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) (r : ℝ) (hr : 1 ≤ r) :
    let K := tfimThermalCriticalCoupling g
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, 5 ≤ h →
      ∀ᶠ M : ℕ in atTop, (∑ F, transverseSkeleton K g M (h*k) h F * Real.rpow F.card r) ≤
        Real.exp (A*k) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨c,C,hc,hC,ht⟩ := critical_aspect_ratios_of_inputs hBG g hg
  obtain ⟨A,hA,hm⟩ := exists_aspect_moment hc hC r hr
  refine ⟨A,hA,?_⟩
  filter_upwards [hm,eventually_ge_atTop 1] with k hm' hk h hh
  filter_upwards [(ht k hk h hh).1] with M hM
  obtain ⟨h₀,h₁,hD,htail⟩ := transverseSkeleton_probability hK hg M (h*k) h
  exact hm' (transverseSkeleton K g M (h*k) h) Finset.card _ h₀ h₁ htail hD hM.1

theorem critical_skeleton_bin_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ a B c : ℝ, 0 < a ∧ 0 < B ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, 5 ≤ h →
      ∀ᶠ M : ℕ in atTop,
        let μ := transverseSkeleton K g M (h*k) h
        ∃ b : ℕ, a*k/2 ≤ (b:ℝ) ∧ (b:ℝ) ≤ Real.exp (B*k) ∧
          c/(k:ℝ)^2 ≤ (orderedMeasuredEventMass μ (fun F => b ≤ F.card ∧ F.card ≤ 2*b))^2 := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨a,B,ha,hB,ht⟩ := critical_skeleton_window_of_inputs hBG g hg
  obtain ⟨c,hc,hb⟩ := exists_aspect_bin ha hB
  refine ⟨a,B,c,ha,hB,hc,?_⟩
  filter_upwards [ht,hb] with k hk hb' h hh
  filter_upwards [hk h hh] with M hM
  obtain ⟨h₀,h₁,-,-⟩ := transverseSkeleton_probability hK hg M (h*k) h
  exact hb' (transverseSkeleton K g M (h*k) h) Finset.card h₀ h₁ hM.2.2

end TFIMCKG
