module

public import TFIMCKG.NewResults.Local.Many

/-!
# The remaining shell estimate

Appendix J.9.1–4. For each fixed aspect it is enough to find disjoint
shells with positive free bias on which failure accompanied by an exit
has small probability. This permits long components whenever the two
prescribed arms already weld. The number of shells is fixed before
choosing the size and mesh thresholds.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter

variable {K g ρ ε : ℝ} {w n M ℓ : ℕ}

def ShellArray.exitFailure [NeZero w] [NeZero n] {z : CylinderVertex w n}
    (L : ShellArray K g ρ M ℓ z) (A B : Set (CylinderVertex w n)) :=
  jointDonorProb (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (graphFKCoupling M (cylinderCoupling K K K) g)
    (fun t => ¬ Weld z A B (t.1 ⊔ t.2) ∧ ¬ L.confined t.1)

theorem ShellArray.weldFailure_le [NeZero w] [NeZero n] {z : CylinderVertex w n}
    {A B : Set (CylinderVertex w n)} (L : ShellArray K g ρ M ℓ z)
    (hK : 0 ≤ K) (hg : 0 < g) (hρ : ρ ≤ 1)
    (hw : 2 ≤ w) (hA : ChartArm z A) (hB : ChartArm z B) :
    weldFailure K g M w n z A B ≤ (1-ρ*Real.exp (-8*g))^ℓ + L.exitFailure A B := by
  rw [weldFailure,← jointDonorProb_eq,jointDonorProb_split _ _ _ (fun t => L.confined t.1)]
  exact add_le_add (L.failure hK hg hρ hw hA hB) le_rfl

/-- Shell supply and control of the unconfined part of the failure event. -/
def ShellExitBound (K g : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ ℓ : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ [NeZero h] [NeZero (h*k)]
      (z : CylinderVertex h (h*k)) (A B : Set (CylinderVertex h (h*k))),
      ChartArm z A → ChartArm z B → ∃ L : ShellArray K g ρ M ℓ z, L.exitFailure A B ≤ ε

theorem ShellExitBound.welding (hK : 0 ≤ K) (hg : 0 < g) (hc : ShellExitBound K g) :
    ChartWeldingBound K g := by
  intro k hk ε hε
  obtain ⟨ρ,hρ,hρ',ht⟩ := hc k hk
  have hp : 0 ≤ 1-ρ*Real.exp (-8*g) :=
    sub_nonneg.mpr ((mul_le_of_le_one_left (Real.exp_pos _).le hρ').trans
      (Real.exp_le_one_iff.mpr (by linarith only [hg])))
  have hp' : 1-ρ*Real.exp (-8*g) < 1 := sub_lt_self _ (mul_pos hρ (Real.exp_pos _))
  obtain ⟨ℓ,hℓ⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp hp').eventually
    (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [ht ℓ _ (half_pos hε),eventually_ge_atTop 2] with h hh hh'
  have : NeZero h := ⟨by omega⟩
  filter_upwards [hh] with M hm hn z A B hA hB
  obtain ⟨L,hL⟩ := hm z A B hA hB
  exact (L.weldFailure_le hK hg hρ' hh' hA hB).trans
    ((add_le_add (le_of_lt hℓ) hL).trans_eq (add_halves ε))

theorem rod_polynomial_gap_of_shells_of_inputs
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g)
    (hc : ShellExitBound (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg :=
  rod_polynomial_gap_of_welding_of_inputs hBG hDSS g hg
    (hc.welding (tfim_thermalCriticalCoupling_pos hg.le).le hg)

end TFIMCKG
