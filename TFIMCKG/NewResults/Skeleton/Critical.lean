module

public import TFIMCKG.NewResults.Skeleton.Empty
public import TFIMCKG.NewResults.Aspect.Window
public import TFIMCKG.NewResults.Aspect.Thermal

/-!
# The critical window for the number of charged shapes

Appendix J.2.2, (J.4)–(J.7), L4881–4897. The y seam is transverse
to the long direction. A single pair of positive constants works for
all large integer aspects and all heights at least five. The mesh can
depend on both spatial dimensions.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [inst : DecidableEq E]
  (s d : E → V) {J : E → ℝ}

theorem skeletonMass_probability (hJ : 0 ≤ J) (p : E → Bool) :
    let μ := skeletonMass s d J p
    let D := signedRatio s d J p
    (∀ F, 0 ≤ μ F) ∧ (∑ F, μ F) = 1 ∧ D ≤ 1 ∧
    ∀ j : ℕ, orderedMeasuredEventMass μ (fun F => 2*j ≤ F.card) ≤ 2*(1-D)^j := by
  rw [Subsingleton.elim inst (fun a b : E => Classical.propDecidable (a = b))]
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  exact ⟨skeletonMass_nonneg s d J p hJ,sum_skeletonMass s d J p,
    signedRatio_le_one s d hJ p,skeletonMass_tail s d hJ p⟩

def transverseSkeleton (K g : ℝ) (M w h : ℕ) :=
  skeletonMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (graphFKCoupling M (cylinderCoupling K K K) g) (transverseSwap w h M)

theorem transverseSkeleton_probability {K g : ℝ} (hK : 0 ≤ K) (hg : 0 < g) (M w h : ℕ) :
    let μ := transverseSkeleton K g M w h
    let D := Real.exp (-seamLoss K g K M w h)
    (∀ F, 0 ≤ μ F) ∧ (∑ F, μ F) = 1 ∧ D ≤ 1 ∧
    ∀ j : ℕ, orderedMeasuredEventMass μ (fun F => 2*j ≤ F.card) ≤ 2*(1-D)^j := by
  have ht := skeletonMass_probability (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (graphFKCoupling_nonneg M _ g hg (cylinderCoupling_nonneg hK hK hK)) (transverseSwap w h M)
  simp only [signedRatio,transverseSwap_coupling] at ht
  simp only [seamLoss,neg_sub]
  exact ht

theorem critical_skeleton_window_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) :
    let K := tfimThermalCriticalCoupling g
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, 5 ≤ h →
      ∀ᶠ M : ℕ in atTop,
        let μ := transverseSkeleton K g M (h*k) h
        orderedMeasuredEventMass μ (fun F => (F.card : ℝ) < a*k) ≤ Real.exp (-a*k) ∧
        orderedMeasuredEventMass μ (fun F => Real.exp (B*k) < (F.card : ℝ)) ≤ Real.exp (-a*k) ∧
        1 - Real.exp (-a*k) ≤ orderedMeasuredEventMass μ
          (fun F => a*k ≤ (F.card : ℝ) ∧ (F.card : ℝ) ≤ Real.exp (B*k)) := by
  intro K
  have hK : 0 ≤ K := (tfim_thermalCriticalCoupling_pos hg.le).le
  obtain ⟨c,C,hc,hC,ht⟩ := critical_aspect_ratios_of_inputs hBG g hg
  obtain ⟨a,B,ha,hB,hb⟩ := exists_aspect_window hc hC
  refine ⟨a,B,ha,hB,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with k hb' hk h hh
  filter_upwards [(ht k hk h hh).1] with M hm
  obtain ⟨h₀,h₁,hD,htail⟩ := transverseSkeleton_probability hK hg M (h*k) h
  exact hb' (transverseSkeleton K g M (h*k) h) Finset.card _ _ h₀ h₁
    (skeletonMass_half_sq_le_cover hK hg M (h*k) (by omega : 1 ≤ h)) htail hD hm.1 hm.2

end TFIMCKG
