module

public import TFIMCKG.NewResults.Slab.Zero
public import TFIMCKG.NewResults.Slab.Response
public import TFIMCKG.NewResults.Slab.Donor
import TFIMCKG.FieldCutThermalCriticalRates

/-!
# The strict donor and the finite-mesh comparison

Choose a single subcritical spatial coupling before fixing a square.
Subdivide each fragment into a multiple of four steps. The resulting
full period is divisible by eight, and the same refinement works for
every choice of the pins, interior and exterior in that square.
-/

public section
namespace TFIMCKG
open Filter

theorem SlabResponseBound.zero (hBG : DisorderedBGPoissonFreeSharpness)
    {g : ℝ} (hg : 0 < g) (hb : SlabResponseBound (tfimThermalCriticalCoupling g) g) :
    SlabZeroEstimates (tfimThermalCriticalCoupling g) g := by
  obtain ⟨k,hk,hlt,hd⟩ := hb.donor (tfim_thermalCriticalCoupling_pos hg.le) hg
  obtain ⟨C,c,hC,hc,H⟩ := slabDonor_decay_of_BGPoissonFree hBG k g hk.le hg hlt
  intro m hm
  refine ⟨c,C,hc,hC.le,?_⟩
  intro L b _
  obtain ⟨l,hl⟩ := eventually_atTop.mp (H L b)
  refine frequently_atTop.mpr fun a => ?_
  let p := l + a + 1
  let r := m * p
  let M := 8 * r - 1
  have hp : 0 < p := Nat.succ_pos _
  have hr : 0 < r := Nat.mul_pos hm hp
  have hp' : p ≤ r := Nat.le_mul_of_pos_left p hm
  have hM : M + 1 = 8*r := by unfold M; omega
  have hlM : l ≤ M := by unfold p at hp'; omega
  have hn : 4*r ≤ M := by omega
  refine ⟨4*p,by unfold p; omega,?_⟩
  intro i j _ _
  have htime : (2 * (m:ℝ))⁻¹ / (↑(4*p : ℕ) : ℝ) = (↑(M+1 : ℕ) : ℝ)⁻¹ := by
    rw [hM, div_eq_mul_inv, ← mul_inv]
    unfold r
    push_cast
    ring
  rw [htime, show m * (4*p) = 4*r by unfold r; ring]
  intro x y s t
  refine (hd L M r hr hM hn b _ (x.val,s) (y.val,t)).trans ?_
  rw [slabCyclePair, slabCycleCoupling_const]
  exact hl M hlM x.val y.val (slabCycleTime hn s) (slabCycleTime hn t)

theorem tfim_rod_comparison_from_response_of_inputs
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g) (hb : SlabResponseBound (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow (min 1 (rodHeatBathGap L b K g
        (by rcases hadm with h | h <;> omega) hg) / ((L : ℝ)^2 + 2)) C ≤
          tfimGaussianKMSGap L b K g :=
  tfim_rod_comparison_from_zero_of_inputs hDSS g hg (hb.zero hBG hg)

end TFIMCKG
