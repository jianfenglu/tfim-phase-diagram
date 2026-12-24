module

public import TFIMCKG.NewResults.Winding.Decay

/-!
# The two subcritical estimates at a common mesh threshold

Appendix I.3.3, L4632–4634. Below criticality both estimates follow
from a single finite donor. The first is independent of all time
labels. The second has only two powers of the spatial side length.
-/

public section
namespace TFIMCKG
open Filter

theorem subcritical_fine_bounds (hBG : DisorderedBGPoissonFreeSharpness)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) (hlt : K < tfimThermalCriticalCoupling g) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L → ∀ᶠ M : ℕ in atTop,
      (∀ (x y : Site L), (L : ℝ)/4 ≤ (rodBoxDistance .periodic x y : ℝ) →
        ∀ s t : Fin (M+1),
          disorderedIsingZeroTwoPoint (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
            (graphFKCoupling M (cylinderCoupling K K K) g) (x,s) (y,t) ≤
              C * Real.exp (-c * L)) ∧
      (8 ≤ L → 1 - Real.exp (cylinderLogZ K g (-K) K M L L) /
        Real.exp (cylinderLogZ K g K K M L L) ≤
          16 * K^2 * C * (L:ℝ)^2 * Real.exp (-c * L)) := by
  obtain ⟨A,a,hA,ha,h⟩ := slabDonor_decay_of_BGPoissonFree hBG K g hK hg hlt
  refine ⟨A,a/4,hA,by positivity,fun L hL => ?_⟩
  filter_upwards [h L .periodic] with M hm
  constructor
  · intro x y hd s t
    rw [cylinderTwoPoint_eq hL]
    exact (hm x y s t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hd ha.le])) hA.le)
  · intro hl
    rw [cylinderLogZ_swap K g (-K) K M L L,← Real.exp_sub,neg_mul]
    refine le_trans ?_ (le_of_eq (show
        16 * (L*K) * (L*K) * (A * Real.exp (-(a/4*L))) =
          16 * K^2 * A * (L:ℝ)^2 * Real.exp (-(a/4*L)) by ring))
    simpa only [seamLoss,neg_sub] using winding_loss_bound hK hg ha hA.le hl hm

/-- The printed powers of the side length hold with a common constant,
also when the spatial interaction vanishes. -/
theorem subcritical_fine_decay_and_fk_tail (hBG : DisorderedBGPoissonFreeSharpness)
    (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g) (hlt : K < tfimThermalCriticalCoupling g) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L → ∀ᶠ M : ℕ in atTop,
      (∀ (x y : Site L), (L : ℝ)/4 ≤ (rodBoxDistance .periodic x y : ℝ) →
        ∀ s t : Fin (M+1),
          disorderedIsingZeroTwoPoint (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
            (graphFKCoupling M (cylinderCoupling K K K) g) (x,s) (y,t) ≤
              C * L * Real.exp (-c * L)) ∧
      (8 ≤ L → 1 - Real.exp (cylinderLogZ K g (-K) K M L L) /
        Real.exp (cylinderLogZ K g K K M L L) ≤ C * (L:ℝ)^4 * Real.exp (-c * L)) := by
  obtain ⟨A,c,hA,hc,h⟩ := subcritical_fine_bounds hBG K g hK hg hlt
  let C := (1+16*K^2)*A
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,c,hC,hc,fun L hL => ?_⟩
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  filter_upwards [h L hL] with M hm
  constructor
  · intro x y hd s t
    refine (hm.1 x y hd s t).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact (le_mul_of_one_le_left hA.le (by simp [sq_nonneg] : 1 ≤ 1+16*K^2)).trans
      (le_mul_of_one_le_right hC.le h1)
  · intro hl
    refine (hm.2 hl).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hA.le)
      (pow_le_pow_right₀ h1 (by decide : 2 ≤ 4)) (sq_nonneg _) hC.le

end TFIMCKG
