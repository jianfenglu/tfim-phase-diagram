module
public import TFIMCKG.CriticalSimonTimeOuter
public import TFIMCKG.CriticalSimonThermal
public import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! Exact integrated shell coefficient at the physical finite-temperature
threshold, with no exp(2g) fee from converting to time zero. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory NormedSpace
open scoped BigOperators Classical Topology Matrix Matrix.Norms.Operator Interval

theorem criticalTimeMean_nonneg (L : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (x y : Site L) :
    0 ≤ criticalTimeMean L b K g x y := by
  apply ge_of_tendsto' (fkCriticalMeshAverage_tendsto_trace L b K g hK hg x y)
  intro M
  change 0 ≤ criticalMeshMean L M b K g x y
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun t _ =>
    (fkCriticalMeshCorrelation_mem_unit L M b K g hK hg x y t).1))

private theorem criticalTimeMean_continuous_K (L : ℕ) (b : Boundary) (g : ℝ)
    (x y : Site L) : Continuous (fun K : ℝ => criticalTimeMean L b K g x y) := by
  let Q (K : ℝ) := hamiltonian L b K g
  have hQ : Continuous Q := by unfold Q hamiltonian; fun_prop
  have hZ : Continuous (fun K => partitionFunction (Q K)) := by
    unfold partitionFunction gibbsWeight
    exact Complex.continuous_re.comp ((exp_continuous.comp hQ.neg).matrix_trace)
  have hn : Continuous (Function.uncurry (fun K u => tfimCriticalTraceCorrelation L b K g x y u)) := by
    unfold Function.uncurry tfimCriticalTraceCorrelation
    change Continuous (fun p : ℝ × ℝ => _ / partitionFunction (Q p.1))
    apply Continuous.div _ (hZ.comp continuous_fst)
      (fun p => (partitionFunction_pos _ (hamiltonian_isHermitian L b p.1 g)).ne')
    apply Complex.continuous_re.comp
    apply Continuous.matrix_trace
    have hq := hQ.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    have hu := (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    have he₁ : Continuous (fun p : ℝ × ℝ => exp ((1-p.2) • (-Q p.1))) :=
      exp_continuous.comp ((continuous_const.sub hu).smul hq.neg)
    have he₂ : Continuous (fun p : ℝ × ℝ => exp (p.2 • (-Q p.1))) :=
      exp_continuous.comp (hu.smul hq.neg)
    exact ((he₁.mul continuous_const).mul he₂).mul continuous_const
  simpa only [criticalTimeMean, intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
    ← integral_Icc_eq_integral_Ioc] using
    (continuous_parametric_integral_of_continuous (μ := volume) hn isCompact_Icc :
      Continuous (fun K => ∫ u in Set.Icc (0:ℝ) 1, tfimCriticalTraceCorrelation L b K g x y u))

theorem thermalExteriorCutMean_time_exit_simon {r R : ℕ} (h : r < R) (K g v : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (hv : 0 ≤ v) :
    thermalExteriorCutMean h K g v none ≤ K *
      ∑ i : CriticalSquareExit r,
        criticalTimeMean (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r i) *
          thermalExteriorCutMean h K g v (some i) :=
  criticalQuantumShell_time_outer_simon (2*r+1) .free K g hK hg (criticalBoxCenter r) (criticalExitInner r)
    criticalExteriorSrc criticalExteriorDst (criticalExitExterior h) id (fun _ => K) (fun _ => v)
    (fun _ => hK) (fun _ => hv)

theorem criticalTimeExit_of_thermalOrder_simon (r : ℕ) (K g : ℝ) (hK : 0 ≤ K) (hg : 0 < g)
    (hOrd : 0 < tfimThermalMagnetization K g) :
    1 ≤ criticalTimeExitCoeff r K g := by
  let E (v : ℝ) : ℝ := Real.exp (2 * ((2*r+1:ℕ):ℝ)^2 * v) - 1
  have hd : Tendsto E (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous E := by unfold E; fun_prop
    have he : E 0 = 0 := by simp [E]
    simpa only [he] using (hc.continuousAt (x := (0:ℝ))).continuousWithinAt.tendsto
  obtain ⟨Q,hQ,hQ₀⟩ := tfimThermalMagnetization_limit hK hg.le
  have heq (v : ℝ) (hv : 0 < v) : thermalInfinitePositiveField K g v = Q v :=
    tendsto_nhds_unique (thermalPositiveField_tendsto hK hg.le hv.le) (hQ v hv)
  change 1 ≤ K * ∑ i : CriticalSquareExit r,
    criticalTimeMean (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r i)
  refine criticalExit_of_approx_thermodynamic _ (fun _=>criticalTimeMean_nonneg _ _ _ _ hK hg _ _) _ hK
    hOrd Q E hQ₀ hd (fun v n i => tfimLongitudinalFiniteMean _ .free K g v (criticalOuterMarked
      (criticalExteriorRadius_gt r n) i)) (fun v n i => thermalExteriorCutMean
      (criticalExteriorRadius_gt r n) K g v i) ?_ ?_ ?_
  · intro v hv i
    rw [← heq v hv]
    exact fieldMean_outerMarked_tendsto r i hK hg.le hv.le
  · intro v hv n i
    exact thermalExteriorCutMean_compare (criticalExteriorRadius_gt r n) K g v hg hv.le i
  · intro v hv n
    exact thermalExteriorCutMean_time_exit_simon (criticalExteriorRadius_gt r n) K g v hK hg hv.le

theorem criticalTimeExit_at_threshold_simon {g : ℝ}
    (hg : 0 < g) (hOrd : (thermalOrderedSet g).Nonempty) (r : ℕ) :
    1 ≤ criticalTimeExitCoeff r (tfimThermalCriticalCoupling g) g := by
  let K := tfimThermalCriticalCoupling g
  have hK : 0 ≤ K := le_csInf hOrd (fun _ h => h.1)
  let k (n : ℕ) := K + 1 / ((n:ℝ)+1)
  have hk : Tendsto k atTop (𝓝 K) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add K
  have hgt (n : ℕ) : K < k n := lt_add_of_pos_right _ (by positivity)
  change 1 ≤ K * ∑ i : CriticalSquareExit r,
    criticalTimeMean (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r i)
  have hc (i : CriticalSquareExit r) : Tendsto (fun n =>
      criticalTimeMean (2*r+1) .free (k n) g (criticalBoxCenter r) (criticalExitInner r i))
      atTop (𝓝 (criticalTimeMean (2*r+1) .free K g (criticalBoxCenter r) (criticalExitInner r i))) :=
    ((criticalTimeMean_continuous_K _ .free g _ _).continuousAt.tendsto.comp hk)
  apply ge_of_tendsto (hk.mul (tendsto_finsetSum _ (fun i _ => hc i)))
  refine Eventually.of_forall (fun n => ?_)
  have hKn := hK.trans (hgt n).le
  exact criticalTimeExit_of_thermalOrder_simon r (k n) g hKn hg
    ((tfimThermal_below_above_threshold hKn hg.le hOrd).2 (hgt n))

end TFIMCKG
