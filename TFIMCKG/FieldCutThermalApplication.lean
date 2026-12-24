module
public import TFIMCKG.FieldCutClassicalExit
/-! Critical and near-critical conclusions at the literal thermal threshold
for both the positive transverse-field and classical branches. The input
is just the finite Ding–Song–Sun comparison over ferromagnetic meshes and
existence of a strictly ordered coupling at the selected field. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology Matrix ComplexOrder

/-- Finite DSS at positive transverse field. The classical endpoint uses
this on finite auxiliary models prior to the spatial-volume limit. -/
def AllThermalCriticalDSS : Prop :=
  ∀ r K g, 0 ≤ K → 0 < g → criticalSquareDSS r K g

theorem critical_exit_at_thermalThreshold_all {g : ℝ}
    (hg : 0 ≤ g) (hOrd : (thermalOrderedSet g).Nonempty)
    (hDSS : AllThermalCriticalDSS) :
    ∀ r : ℕ,
      1 ≤ tfimThermalCriticalCoupling g * Real.exp (2*g) *
      ∑ e : CriticalSquareExit r,
        criticalBornCorrelation (2*r+1) .free (tfimThermalCriticalCoupling g) g
          (criticalBoxCenter r) (criticalExitInner r e) := by
  rcases hg.eq_or_lt with hz|hp
  · subst g
    let K := tfimThermalCriticalCoupling 0
    have hK : 0 ≤ K := le_csInf hOrd (fun _ h => h.1)
    let k (n : ℕ) := K + 1 / ((n:ℝ)+1)
    have hk : Tendsto k atTop (𝓝 K) := by
      simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add K
    have hgt (n : ℕ) : K < k n := lt_add_of_pos_right _ (by positivity)
    intro r
    refine criticalExit_at_limit_of_ordered_side k K (Real.exp (2*0))
      (fun j e => criticalBornCorrelation (2*r+1) .free (k j) 0
        (criticalBoxCenter r) (criticalExitInner r e))
      (fun e => criticalBornCorrelation (2*r+1) .free K 0
        (criticalBoxCenter r) (criticalExitInner r e)) hk
      (fun e => (criticalBornCorrelation_continuous _ .free 0 _ _).continuousAt.tendsto.comp hk) ?_
    refine Eventually.of_forall fun n => ?_
    have hKn : 0 ≤ k n := hK.trans (hgt n).le
    exact criticalSquareExit_of_classicalThermalOrder r (k n) hKn
      (fun a ha => hDSS r (k n) a hKn ha)
      ((tfimThermal_below_above_threshold hKn le_rfl hOrd).2 (hgt n))
  · exact criticalThermalThreshold_exit_sums hp hOrd (fun r k hlt =>
      hDSS r k g ((le_csInf hOrd (fun _ h => h.1)).trans hlt.le) hp)

theorem critical_thermalThreshold_pos_all {g : ℝ}
    (hg : 0 ≤ g) (hOrd : (thermalOrderedSet g).Nonempty)
    (hDSS : AllThermalCriticalDSS) : 0 < tfimThermalCriticalCoupling g := by
  have hK : 0 ≤ tfimThermalCriticalCoupling g := le_csInf hOrd (fun _ h => h.1)
  refine lt_of_le_of_ne hK (fun hzero => ?_)
  have h := critical_exit_at_thermalThreshold_all hg hOrd hDSS 2
  rw [← hzero] at h
  norm_num at h

theorem critical_freeShell_at_thermalThreshold_all {g : ℝ}
    (hg : 0 ≤ g) (hOrd : (thermalOrderedSet g).Nonempty) (hDSS : AllThermalCriticalDSS) :
    let K := tfimThermalCriticalCoupling g
    ∀ r : ℕ, 2 ≤ r → ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
      (1 / (8*K*Real.exp (2*g))) / ((r:ℝ)+1) ≤
        criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) y := by
  intro K
  exact criticalFreeShell_of_ordered_exit_sums K g (critical_thermalThreshold_pos_all hg hOrd hDSS)
    (fun _ => K) tendsto_const_nhds (fun r _ =>
      Eventually.of_forall (fun _ => critical_exit_at_thermalThreshold_all hg hOrd hDSS r))

theorem tfim_critical_three_rates_of_thermalThreshold_all {g : ℝ}
    (hg : 0 ≤ g) (hOrd : (thermalOrderedSet g).Nonempty) (hDSS : AllThermalCriticalDSS) :
    let K := tfimThermalCriticalCoupling g
    ∃ A : ℝ, 0 < A ∧ ∀ (L : ℕ) (b : Boundary), 8 ≤ L →
      let σ := gibbsDensity _ (hamiltonian_isHermitian L b K g)
      let η := A * Real.log ((L:ℝ)+2)^6 / (L:ℝ)^2
      tfimGaussianKMSGap L b K g ≤ η ∧
      (∀ α : ℝ, (∀ ρ : FaithfulDensityMatrix (SpinConfig (Site L)),
        α * umegakiEntropy ρ σ ≤ gaussianEntropyProduction (hamiltonian_isHermitian L b K g)
          (pauliProposals L) ρ) → α ≤ 2 * η) ∧
      (∀ t : ℝ, 0 ≤ t → (∀ ρ : Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ,
        ρ.PosSemidef → ρ.trace=1 → matrixTraceNorm
          (gaussianStateEvolution (hamiltonian_isHermitian L b K g) (pauliProposals L) t ρ-σ.matrix)/2 ≤ 1/4) →
        Real.log 2 / η ≤ t) := by
  intro K
  have hK : 0 < K := critical_thermalThreshold_pos_all hg hOrd hDSS
  let c := 1 / (8*K*Real.exp (2*g))
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨A,hA,hR⟩ := tfim_critical_three_rates_of_born_signal K g (1/8) c (by norm_num) hc
  refine ⟨A,hA,?_⟩
  intro L b hL
  obtain ⟨x,y,hd,hpair⟩ := criticalWindow_spanning_of_shell K g c hK.le hg hc
    (critical_freeShell_at_thermalThreshold_all hg hOrd hDSS) L hL b
  exact hR L b x y hd hpair

theorem tfim_near_critical_infimum_at_thermalThreshold_all {g : ℝ}
    (hg : 0 ≤ g) (hOrd : (thermalOrderedSet g).Nonempty) (hDSS : AllThermalCriticalDSS) :
    let K := tfimThermalCriticalCoupling g
    ∃ D>(0:ℝ),∀ N:ℕ,∃ δ₀>(0:ℝ),∀ δ:ℝ,0<δ→δ≤δ₀→∀ b:Boundary,
      let η:=D*δ*Real.log (1/δ)^5
      sInf {a:ℝ | ∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧ a=tfimGaussianKMSGap L b (K-δ) g} ≤η ∧
      sInf {a:ℝ | ∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧ a=tfimGaussianOrdinaryMLSI L b (K-δ) g} ≤2*η := by
  intro K
  have hK : 0 < K := critical_thermalThreshold_pos_all hg hOrd hDSS
  exact tfim_disordered_infimum_optimal_rates_of_shell hK hg
    (show 0 < 1/(8*K*Real.exp (2*g)) by positivity)
    (critical_freeShell_at_thermalThreshold_all hg hOrd hDSS)

end TFIMCKG
