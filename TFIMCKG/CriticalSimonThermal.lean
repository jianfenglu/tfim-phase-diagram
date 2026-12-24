module
public import TFIMCKG.CriticalSimonFiniteOuter
public import TFIMCKG.FieldCutThermalApplication
/-! At the true thermal threshold, all static and dynamical critical upper
bounds follow from existence of a strictly ordered point alone. Finite
Simon–Lieb with a permanent exterior ghost and a weak field does not
require a separate susceptibility theorem or Ding–Song–Sun. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology Matrix ComplexOrder

theorem thermalExteriorCutMean_exit_simon {r R : ℕ} (h : r < R) (K g v : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 ≤ v) :
    thermalExteriorCutMean h K g v none ≤ K * Real.exp (2*g) *
      ∑ i : CriticalSquareExit r,
        criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r i) *
          thermalExteriorCutMean h K g v (some i) :=
  criticalQuantumShell_finite_outer_simon (2*r+1) .free K g hK hg (criticalBoxCenter r) (criticalExitInner r)
    criticalExteriorSrc criticalExteriorDst (criticalExitExterior h) id (fun _ => K) (fun _ => v)
    (fun _ => hK) (fun _ => hv)

theorem thermalExteriorCutMean_exit_simon_all {r R : ℕ} (h : r < R) (K g v : ℝ)
    (hK : 0 ≤ K) (hg : 0 ≤ g) (hv : 0 ≤ v) :
    thermalExteriorCutMean h K g v none ≤ K * Real.exp (2*g) *
      ∑ i : CriticalSquareExit r,
        criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r i) *
          thermalExteriorCutMean h K g v (some i) := by
  rcases hg.eq_or_lt with hz|hp
  · subst g
    let ε (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
    have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
    have hleft := (thermalExteriorCutMean_field_continuous h K v none).continuousAt (x:=0)
    have hs (i : CriticalSquareExit r) : Tendsto (fun g : ℝ =>
        criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r i) *
          thermalExteriorCutMean h K g v (some i)) (𝓝 0) (𝓝 (
        criticalBornCorrelation (2*r+1) .free K 0 (criticalBoxCenter r) (criticalExitInner r i) *
          thermalExteriorCutMean h K 0 v (some i))) :=
      ((criticalWindow_field_continuous _ .free K _ _).continuousAt.tendsto).mul
        ((thermalExteriorCutMean_field_continuous h K v (some i)).continuousAt.tendsto)
    have he : Tendsto (fun g : ℝ => K * Real.exp (2*g)) (𝓝 0) (𝓝 (K*Real.exp (2*0))) := by
      have hc : Continuous (fun g : ℝ => K * Real.exp (2*g)) := by fun_prop
      exact (hc.continuousAt (x:=0)).tendsto
    exact le_of_tendsto_of_tendsto' (hleft.tendsto.comp hε)
      ((he.mul (tendsto_finsetSum _ (fun i _ => hs i))).comp hε)
      (fun n => thermalExteriorCutMean_exit_simon h K (ε n) v hK (hpos n) hv)
  · exact thermalExteriorCutMean_exit_simon h K g v hK hp hv

theorem criticalSquareExit_of_thermalOrder_simon (r : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hOrd : 0 < tfimThermalMagnetization K g) :
    1 ≤ K * Real.exp (2*g) * ∑ i : CriticalSquareExit r,
      criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r i) := by
  let E (v : ℝ) : ℝ := Real.exp (2 * ((2*r+1:ℕ):ℝ)^2 * v) - 1
  have hd : Tendsto E (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous E := by unfold E; fun_prop
    have he : E 0 = 0 := by simp [E]
    simpa only [he] using (hc.continuousAt (x := (0:ℝ))).continuousWithinAt.tendsto
  obtain ⟨Q,hQ,hQ₀⟩ := tfimThermalMagnetization_limit hK hg
  have heq (v : ℝ) (hv : 0 < v) : thermalInfinitePositiveField K g v = Q v :=
    tendsto_nhds_unique (thermalPositiveField_tendsto hK hg hv.le) (hQ v hv)
  have hnonneg (i : CriticalSquareExit r) :
      0 ≤ criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r i) := by
    rcases hg.eq_or_lt with hz|hp
    · subst g; exact criticalBornCorrelation_classical_nonneg _ _ _ hK _ _
    · exact criticalBornCorrelation_nonneg _ _ _ _ hK hp _ _
  refine criticalExit_of_approx_thermodynamic _ hnonneg _ (by positivity)
    hOrd Q E hQ₀ hd (fun v n i => tfimLongitudinalFiniteMean _ .free K g v (criticalOuterMarked
      (criticalExteriorRadius_gt r n) i)) (fun v n i => thermalExteriorCutMean
      (criticalExteriorRadius_gt r n) K g v i) ?_ ?_ ?_
  · intro v hv i
    rw [← heq v hv]
    exact fieldMean_outerMarked_tendsto r i hK hg hv.le
  · intro v hv n i
    exact thermalExteriorCutMean_compare_nonneg (criticalExteriorRadius_gt r n) K g v hg hv.le i
  · intro v hv n
    exact thermalExteriorCutMean_exit_simon_all (criticalExteriorRadius_gt r n) K g v hK hg hv.le

theorem critical_exit_at_thermalThreshold_simon {g : ℝ}
    (hg : 0 ≤ g) (hOrd : (thermalOrderedSet g).Nonempty) (r : ℕ) :
    let K := tfimThermalCriticalCoupling g
    1 ≤ K * Real.exp (2*g) * ∑ e : CriticalSquareExit r,
      criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r e) := by
  intro K
  have hK : 0 ≤ K := le_csInf hOrd (fun _ h => h.1)
  let k (n : ℕ) := K + 1 / ((n:ℝ)+1)
  have hk : Tendsto k atTop (𝓝 K) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add K
  have hgt (n : ℕ) : K < k n := lt_add_of_pos_right _ (by positivity)
  refine criticalExit_at_limit_of_ordered_side k K (Real.exp (2*g))
    (fun j e => criticalBornCorrelation (2*r+1) .free (k j) g
      (criticalBoxCenter r) (criticalExitInner r e))
    (fun e => criticalBornCorrelation (2*r+1) .free K g
      (criticalBoxCenter r) (criticalExitInner r e)) hk
    (fun e => (criticalBornCorrelation_continuous _ .free g _ _).continuousAt.tendsto.comp hk) ?_
  refine Eventually.of_forall fun n => ?_
  have hKn : 0 ≤ k n := hK.trans (hgt n).le
  exact criticalSquareExit_of_thermalOrder_simon r (k n) g hKn hg
    ((tfimThermal_below_above_threshold hKn hg hOrd).2 (hgt n))

theorem critical_thermalThreshold_pos_simon {g : ℝ}
    (hg : 0 ≤ g) (hOrd : (thermalOrderedSet g).Nonempty) : 0 < tfimThermalCriticalCoupling g := by
  have hK : 0 ≤ tfimThermalCriticalCoupling g := le_csInf hOrd (fun _ h => h.1)
  refine lt_of_le_of_ne hK (fun hzero => ?_)
  have h := critical_exit_at_thermalThreshold_simon hg hOrd 2
  dsimp only at h
  rw [← hzero] at h
  norm_num at h

theorem critical_freeShell_at_thermalThreshold_simon {g : ℝ}
    (hg : 0 ≤ g) (hOrd : (thermalOrderedSet g).Nonempty) :
    let K := tfimThermalCriticalCoupling g
    ∀ r : ℕ, 2 ≤ r → ∃ y : Site (2*r+1), criticalBoxBoundary r y ∧
      (1 / (8*K*Real.exp (2*g))) / ((r:ℝ)+1) ≤
        criticalBornCorrelation (2*r+1) .free K g (criticalBoxCenter r) y := by
  intro K
  exact criticalFreeShell_of_ordered_exit_sums K g (critical_thermalThreshold_pos_simon hg hOrd)
    (fun _ => K) tendsto_const_nhds (fun r _ =>
      Eventually.of_forall (fun _ => critical_exit_at_thermalThreshold_simon hg hOrd r))

theorem tfim_critical_three_rates_of_thermalThreshold_simon {g : ℝ}
    (hg : 0 ≤ g) (hOrd : (thermalOrderedSet g).Nonempty) :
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
  have hK : 0 < K := critical_thermalThreshold_pos_simon hg hOrd
  let c := 1 / (8*K*Real.exp (2*g))
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨A,hA,hR⟩ := tfim_critical_three_rates_of_born_signal K g (1/8) c (by norm_num) hc
  refine ⟨A,hA,?_⟩
  intro L b hL
  obtain ⟨x,y,hd,hpair⟩ := criticalWindow_spanning_of_shell K g c hK.le hg hc
    (critical_freeShell_at_thermalThreshold_simon hg hOrd) L hL b
  exact hR L b x y hd hpair

theorem tfim_near_critical_infimum_at_thermalThreshold_simon {g : ℝ}
    (hg : 0 ≤ g) (hOrd : (thermalOrderedSet g).Nonempty) :
    let K := tfimThermalCriticalCoupling g
    ∃ D>(0:ℝ),∀ N:ℕ,∃ δ₀>(0:ℝ),∀ δ:ℝ,0<δ→δ≤δ₀→∀ b:Boundary,
      let η:=D*δ*Real.log (1/δ)^5
      sInf {a:ℝ | ∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧ a=tfimGaussianKMSGap L b (K-δ) g} ≤η ∧
      sInf {a:ℝ | ∃ L:ℕ,N≤L ∧ 0<L ∧ Even L ∧ a=tfimGaussianOrdinaryMLSI L b (K-δ) g} ≤2*η := by
  intro K
  have hK : 0 < K := critical_thermalThreshold_pos_simon hg hOrd
  exact tfim_disordered_infimum_optimal_rates_of_shell hK hg
    (show 0 < 1/(8*K*Real.exp (2*g)) by positivity)
    (critical_freeShell_at_thermalThreshold_simon hg hOrd)

end TFIMCKG
