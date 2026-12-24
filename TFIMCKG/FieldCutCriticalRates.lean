module
public import TFIMCKG.FieldCutExteriorExit
/-! Pass from the strict ordered side to the actual critical coupling using
only continuity of finite Born correlations. No continuity of the
thermodynamic order parameter at the curve is needed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology Matrix ComplexOrder

theorem criticalThermalThreshold_exit_sums {g : ℝ}
    (hg : 0 < g) (hOrd : (thermalOrderedSet g).Nonempty)
    (hDSS : ∀ r k, tfimThermalCriticalCoupling g < k → criticalSquareDSS r k g) :
    ∀ r : ℕ,
      1 ≤ tfimThermalCriticalCoupling g * Real.exp (2*g) *
      ∑ e : CriticalSquareExit r,
        criticalBornCorrelation (2*r+1) .free (tfimThermalCriticalCoupling g) g
          (criticalBoxCenter r) (criticalExitInner r e) := by
  let K := tfimThermalCriticalCoupling g
  have hK : 0 ≤ K := le_csInf hOrd (fun _ h => h.1)
  let k (n : ℕ) := K + 1 / ((n:ℝ)+1)
  have hk : Tendsto k atTop (𝓝 K) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add K
  have hgt (n : ℕ) : K < k n := lt_add_of_pos_right _ (by positivity)
  intro r
  refine criticalExit_at_limit_of_ordered_side k K (Real.exp (2*g))
    (fun j e => criticalBornCorrelation (2*r+1) .free (k j) g
      (criticalBoxCenter r) (criticalExitInner r e))
    (fun e => criticalBornCorrelation (2*r+1) .free K g
      (criticalBoxCenter r) (criticalExitInner r e)) hk
    (fun e => (criticalBornCorrelation_continuous _ .free g _ _).continuousAt.tendsto.comp hk) ?_
  exact Eventually.of_forall fun n =>
    criticalSquareExit_of_thermalOrder r (k n) g (hK.trans (hgt n).le) hg
      (hDSS r (k n) (hgt n))
      ((tfimThermal_below_above_threshold (hK.trans (hgt n).le) hg.le hOrd).2 (hgt n))

/-- Once the ordered set is nonempty, even positivity of the critical
coupling follows from the same finite exit estimate. -/
theorem criticalThermalThreshold_pos {g : ℝ}
    (hg : 0 < g) (hOrd : (thermalOrderedSet g).Nonempty)
    (hDSS : ∀ r k, tfimThermalCriticalCoupling g < k → criticalSquareDSS r k g) :
    0 < tfimThermalCriticalCoupling g := by
  have hK : 0 ≤ tfimThermalCriticalCoupling g := le_csInf hOrd (fun _ h => h.1)
  refine lt_of_le_of_ne hK (fun hzero => ?_)
  have h := criticalThermalThreshold_exit_sums hg hOrd hDSS 2
  rw [← hzero] at h
  norm_num at h

theorem criticalFreeShell_of_thermalThreshold {g : ℝ}
    (hg : 0 < g) (hOrd : (thermalOrderedSet g).Nonempty)
    (hDSS : ∀ r k, tfimThermalCriticalCoupling g < k → criticalSquareDSS r k g) :
    ∀ r : ℕ, 2 ≤ r → ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
      (1 / (8*tfimThermalCriticalCoupling g*Real.exp (2*g))) / ((r:ℝ)+1) ≤
        criticalBornCorrelation (2*r+1) .free (tfimThermalCriticalCoupling g) g (criticalBoxCenter r) y := by
  let K := tfimThermalCriticalCoupling g
  exact criticalFreeShell_of_ordered_exit_sums K g (criticalThermalThreshold_pos hg hOrd hDSS)
    (fun _ => K) tendsto_const_nhds (fun r _ =>
      Eventually.of_forall (fun _ => criticalThermalThreshold_exit_sums hg hOrd hDSS r))

/-- Exact positive-field critical dynamical conclusions with explicit finite
Ding–Song–Sun input and a genuine positive finite transition. -/
theorem tfim_critical_three_rates_of_thermalThreshold {g : ℝ}
    (hg : 0 < g) (hOrd : (thermalOrderedSet g).Nonempty)
    (hDSS : ∀ r k, tfimThermalCriticalCoupling g < k → criticalSquareDSS r k g) :
    let K := tfimThermalCriticalCoupling g
    ∃ A : ℝ, 0 < A ∧ ∀ (L : ℕ) (b : Boundary), 8 ≤ L →
      let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
      let η := A * Real.log ((L:ℝ)+2)^6 / (L:ℝ)^2
      tfimGaussianKMSGap L b K g ≤ η ∧
      (∀ α : ℝ, (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        α * umegakiEntropy ρ σ ≤ gaussianEntropyProduction (hamiltonian_isHermitian L b K g)
          (pauliProposals L) ρ) → α ≤ 2 * η) ∧
      (∀ t : ℝ, 0 ≤ t → (∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
        ρ.PosSemidef → ρ.trace = 1 → matrixTraceNorm
          (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ-σ.matrix)/2 ≤ 1/4) →
        Real.log 2 / η ≤ t) := by
  intro K
  have hK : 0 < K := criticalThermalThreshold_pos hg hOrd hDSS
  apply tfim_critical_three_rates_of_free_shell K g (1 / (8*K*Real.exp (2*g))) hK.le hg
  · positivity
  · exact criticalFreeShell_of_thermalThreshold hg hOrd hDSS

end TFIMCKG
