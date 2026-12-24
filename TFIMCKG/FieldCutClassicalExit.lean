module
public import TFIMCKG.FieldCutCriticalRates
public import TFIMCKG.CriticalWindowClassicalEndpoint
/-! For fixed finite volumes all the response observables are continuous
at zero transverse field. Take that limit first, before making either
thermodynamic or weak-longitudinal-field passage. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

private def classicalExitSeq (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

private theorem classicalExitSeq_pos (n : ℕ) : 0 < classicalExitSeq n := by
  unfold classicalExitSeq
  positivity

private theorem classicalExitSeq_tendsto : Tendsto classicalExitSeq atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem thermalExteriorCutMean_field_continuous {r R : ℕ} (h : r < R) (K v : ℝ)
    (i : Option (CriticalSquareExit r)) :
    Continuous (fun g => thermalExteriorCutMean h K g v i) :=
  ghostPinnedQuantumMean_field_continuous _ _ _ _ _ _

theorem tfimLongitudinalFiniteMean_field_continuous (L : ℕ) (b : Boundary) (K v : ℝ) (x : Site L) :
    Continuous (fun g => tfimLongitudinalFiniteMean L b K g v x) := by
  simpa only [fieldGhost_quantumMean_eq] using
    (ghostPinnedQuantumMean_field_continuous
      (spinSpatialSrc (L:=L) (b:=b)) spinSpatialDst id (fun _ => K) (fun _ => v) x)

theorem thermalExteriorCutMean_compare_nonneg {r R : ℕ} (h : r < R) (K g v : ℝ)
    (hg : 0 ≤ g) (hv : 0 ≤ v) (i : Option (CriticalSquareExit r)) :
    |thermalExteriorCutMean h K g v i -
      tfimLongitudinalFiniteMean (2*R+1) .free K g v (criticalOuterMarked h i)| ≤
      Real.exp (2 * ((2*r+1:ℕ):ℝ)^2 * v) - 1 := by
  rcases hg.eq_or_lt with hz|hp
  · subst g
    have h₁ := (thermalExteriorCutMean_field_continuous h K v i).continuousAt (x:=0)
    have h₂ := (tfimLongitudinalFiniteMean_field_continuous (2*R+1) .free K v
      (criticalOuterMarked h i)).continuousAt (x:=0)
    exact le_of_tendsto' ((h₁.tendsto.comp classicalExitSeq_tendsto).sub
      (h₂.tendsto.comp classicalExitSeq_tendsto)).abs (fun n =>
        thermalExteriorCutMean_compare h K _ v (classicalExitSeq_pos n) hv i)
  · exact thermalExteriorCutMean_compare h K g v hp hv i

theorem thermalExteriorCutMean_classical_exit {r R : ℕ} (h : r < R) (K v : ℝ)
    (hK : 0 ≤ K) (hv : 0 ≤ v) (hDSS : ∀ g > 0, criticalSquareDSS r K g) :
    thermalExteriorCutMean h K 0 v none ≤ K * Real.exp (2*0) *
      ∑ i : CriticalSquareExit r,
        criticalBornCorrelation (2*r+1) .free K 0 (criticalBoxCenter r) (criticalExitInner r i) *
          thermalExteriorCutMean h K 0 v (some i) := by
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
  exact le_of_tendsto_of_tendsto' (hleft.tendsto.comp classicalExitSeq_tendsto)
    ((he.mul (tendsto_finsetSum _ (fun i _ => hs i))).comp classicalExitSeq_tendsto)
    (fun n => thermalExteriorCutMean_exit h K _ v hK (classicalExitSeq_pos n) hv
      (hDSS _ (classicalExitSeq_pos n)))

theorem criticalBornCorrelation_classical_nonneg (L : ℕ) (b : Boundary) (K : ℝ)
    (hK : 0 ≤ K) (x y : Site L) :
    0 ≤ criticalBornCorrelation L b K 0 x y :=
  ge_of_tendsto' ((criticalWindow_field_continuous L b K x y).continuousAt (x:=0) |>.tendsto.comp
    classicalExitSeq_tendsto) (fun n => criticalBornCorrelation_nonneg L b K _ hK (classicalExitSeq_pos n) x y)

theorem criticalSquareExit_of_classicalThermalOrder (r : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hDSS : ∀ g > 0, criticalSquareDSS r K g) (hOrd : 0 < tfimThermalMagnetization K 0) :
    1 ≤ K * Real.exp (2*0) * ∑ i : CriticalSquareExit r,
      criticalBornCorrelation (2*r+1) .free K 0 (criticalBoxCenter r) (criticalExitInner r i) := by
  let E (v : ℝ) : ℝ := Real.exp (2 * ((2*r+1:ℕ):ℝ)^2 * v) - 1
  have hd : Tendsto E (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous E := by unfold E; fun_prop
    have he : E 0 = 0 := by simp [E]
    simpa only [he] using (hc.continuousAt (x := (0:ℝ))).continuousWithinAt.tendsto
  obtain ⟨Q,hQ,hQ₀⟩ := tfimThermalMagnetization_limit hK (le_rfl : (0:ℝ) ≤ 0)
  have heq (v : ℝ) (hv : 0 < v) : thermalInfinitePositiveField K 0 v = Q v :=
    tendsto_nhds_unique (thermalPositiveField_tendsto hK le_rfl hv.le) (hQ v hv)
  refine criticalExit_of_approx_thermodynamic _ (fun i =>
    criticalBornCorrelation_classical_nonneg (2*r+1) .free K hK _ _) _ (by positivity)
    hOrd Q E hQ₀ hd (fun v n i => tfimLongitudinalFiniteMean _ .free K 0 v (criticalOuterMarked
      (criticalExteriorRadius_gt r n) i)) (fun v n i => thermalExteriorCutMean
      (criticalExteriorRadius_gt r n) K 0 v i) ?_ ?_ ?_
  · intro v hv i
    rw [← heq v hv]
    exact fieldMean_outerMarked_tendsto r i hK le_rfl hv.le
  · intro v hv n i
    exact thermalExteriorCutMean_compare_nonneg (criticalExteriorRadius_gt r n) K 0 v le_rfl hv.le i
  · intro v hv n
    exact thermalExteriorCutMean_classical_exit (criticalExteriorRadius_gt r n) K v hK hv.le hDSS

end TFIMCKG
