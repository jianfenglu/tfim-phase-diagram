module

public import TFIMCKG.NewResults.Lift.Connector
public import TFIMCKG.NewResults.Lift.Separation

/-!
# Welding spatial arms suffices for the rod estimate

J.9.1 and J.10.2, L5363–5371 and L5488–5492. The finite donor uses
one parity graph and the shared reserve. The quantifiers over the start
site and the two sets come after both size thresholds.
-/

@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

theorem donorMass_mono {V E : Type} [Fintype E] (s d : E → V) {J : E → ℝ}
    (hJ : 0 ≤ J) {A B : (E → Bool) → Prop} (h : ∀ U, A U → B U) :
    donorMass s d J A ≤ donorMass s d J B := by
  have ht := donorMass_union (C := fun _ => False) s d hJ (fun U a => Or.inl (h U a))
  simpa [donorMass] using ht

/-- Failure event for two prescribed arms in one longitudinal chart. -/
def weldFailure (K g : ℝ) (M h n : ℕ) [NeZero n]
    (z : CylinderVertex h n) (A B : Set (CylinderVertex h n)) :=
  donorMass (graphFKSrc cylinderSrc) (graphFKDst cylinderDst)
    (graphFKCoupling M (cylinderCoupling K K K) g) (fun U => ¬ Weld z A B U)

/-- Local input for every fixed aspect, in the successive grid and size limits. -/
def ChartWeldingBound (K g : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
    ∀ [NeZero (h*k)] (z : CylinderVertex h (h*k)) (A B : Set (CylinderVertex h (h*k))),
      ChartArm z A → ChartArm z B → weldFailure K g M h (h*k) z A B ≤ ε

variable {K g : ℝ}

theorem ChartWeldingBound.contact (hK : 0 ≤ K) (hg : 0 < g) (hw : ChartWeldingBound K g) :
    ContactFailureBound K g := by
  intro k hk ε hε
  filter_upwards [hw k hk ε hε,eventually_ge_atTop 2] with h hh hh₂
  have hn : 2 ≤ h*k := hh₂.trans (Nat.le_mul_of_pos_right h hk)
  have : NeZero (h*k) := ⟨by omega⟩
  filter_upwards [hh] with M hm P u v hu hv he
  obtain ⟨A,B,hA,hB,hc⟩ := exists_chart_arms hn hu hv he
  refine le_trans ?_ (hm _ _ _ hA hB)
  exact donorMass_mono _ _ (graphFKCoupling_nonneg _ _ _ hg (cylinderCoupling_nonneg hK hK hK))
    (fun U hs hc' => hc U hc' hs)

theorem rod_polynomial_gap_of_welding_of_inputs
    (hBG : DisorderedBGPoissonFreeSharpness) (hDSS : DisorderedStandardFiniteDSSSingleSite)
    (g : ℝ) (hg : 0 < g)
    (hw : ChartWeldingBound (tfimThermalCriticalCoupling g) g) :
    let K := tfimThermalCriticalCoupling g
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (L : ℕ) (b : Boundary)
      (hadm : (b = .free ∧ 1 ≤ L) ∨ (b = .periodic ∧ 3 ≤ L)),
      c * Real.rpow ((L : ℝ) + 2) (-C) ≤
        rodHeatBathGap L b K g (by rcases hadm with h | h <;> omega) hg := by
  have hK := (tfim_thermalCriticalCoupling_pos hg.le).le
  exact rod_polynomial_gap_of_selection_of_inputs hBG hDSS g hg
    ((hw.contact hK hg).selection hK hg)

end TFIMCKG
