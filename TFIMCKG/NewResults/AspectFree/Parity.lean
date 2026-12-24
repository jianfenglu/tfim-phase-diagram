module

public import TFIMCKG.NewResults.AspectFree.Bounded
public import TFIMCKG.NewResults.Charge.Fourier

/-!
# A single free parity graph

Appendix J.3.6, p. 126, L5065. Project the unbiased, unconditioned
parity measure onto the odd aggregate seam charge. The probability
in the physical model is obtained as the limit of these mesh probabilities.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter Topology
open scoped Classical

theorem odd_seam_probability {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [inst : DecidableEq E]
    (s d : E → V) (J : E → ℝ) (p : E → Bool) :
    orderedMeasuredEventMass (cycleMass s d J) (fun Q => seamCharge Q p = 1) /
      (∑ Q, cycleMass s d J Q) = (1 - signedRatio s d J p) / 2 := by
  rw [Subsingleton.elim inst (fun a b : E => Classical.propDecidable (a = b))]
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  rw [div_eq_iff (sum_cycleMass_pos s d J).ne',orderedMeasuredEventMass,
    div_mul_eq_mul_div,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),sub_mul,one_mul]
  have ht := signedRatio_mul_sum s d J p
  rw [ht,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rcases simonBit_eq_zero_or_one (seamCharge Q p) with h|h <;>
    simp [h,simonChar_zero,simonChar_one,spin]
  ring

def freeOddProbability (K g : ℝ) (M w h : ℕ) :=
  let s := graphFKSrc (M := M) (cylinderSrc (w := w) (h := h))
  let d := graphFKDst (M := M) (cylinderDst (w := w) (h := h))
  let J := graphFKCoupling (V := CylinderVertex w h) M (cylinderCoupling (w := w) (h := h) K 0 K) g
  orderedMeasuredEventMass (cycleMass s d J) (fun Q => seamCharge Q (transverseSwap w h M) = 1) /
    (∑ Q, cycleMass s d J Q)

theorem freeOddProbability_eq (K g : ℝ) (M w h : ℕ) :
    freeOddProbability K g M w h = (1 - Real.exp (-seamLoss K g 0 M w h)) / 2 := by
  rw [freeOddProbability,odd_seam_probability,signedRatio,transverseSwap_coupling,seamLoss,neg_sub]
  rfl

theorem freeOddProbability_tendsto (K g : ℝ) (hg : 0 < g) (w h : ℕ) :
    Tendsto (fun M => freeOddProbability K g M w h) atTop
      (𝓝 ((1 - Real.exp (-thermalSeamLoss K g 0 w h)) / 2)) := by
  simp_rw [freeOddProbability_eq]
  exact ((seamLoss_tendsto K g 0 hg w h).neg.rexp.const_sub 1).div_const 2

theorem critical_freeOddProbability_of_inputs (hBG : DisorderedBGPoissonFreeSharpness)
    (g : ℝ) (hg : 0 < g) (A : ℕ) :
    let K := tfimThermalCriticalCoupling g
    ∃ c : ℝ, 0 < c ∧ ∀ w h : ℕ, 1 ≤ w → 1 ≤ h → w ≤ A*h → h ≤ A*w →
      (∀ᶠ M : ℕ in atTop, c/2 ≤ freeOddProbability K g M w h) ∧
      c/2 ≤ (1 - Real.exp (-thermalSeamLoss K g 0 w h)) / 2 := by
  intro K
  obtain ⟨c,hc,hw⟩ := critical_free_winding_of_inputs hBG g hg A
  refine ⟨c,hc,fun w h hw' hh ha ha' => ?_⟩
  obtain ⟨h₁,h₂⟩ := hw w h hw' hh ha ha'
  refine ⟨?_,div_le_div_of_nonneg_right h₂ zero_le_two⟩
  filter_upwards [h₁] with M hM
  rw [freeOddProbability_eq]
  exact div_le_div_of_nonneg_right hM zero_le_two

end TFIMCKG
