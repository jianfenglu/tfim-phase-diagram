module
public import TFIMCKG.FieldCutFiniteExit
public import TFIMCKG.FieldCutThreshold
/-! Removing finitely many longitudinal fields need not preserve the exact
positive-field thermodynamic mean. The resulting error vanishes only when
the longitudinal field is sent to zero, *after* the volume limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

theorem criticalBornCorrelation_nonneg (L : ℕ) (b : Boundary) (K g : ℝ)
    (hK : 0 ≤ K) (hg : 0 < g) (x y : Site L) :
    0 ≤ criticalBornCorrelation L b K g x y :=
  ge_of_tendsto' (fkTrotterSameTimeConnection_tendsto L b K g hg x y)
    (fun M => (fkCriticalMeshCorrelation_mem_unit L M b K g hK hg x y 0).1)

theorem criticalExit_of_approx_thermodynamic {I : Type*} [Fintype I]
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (G : ℝ) (hG : 0 ≤ G)
    {m : ℝ} (hm : 0 < m) (Q δ : ℝ → ℝ)
    (hQ : Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 m))
    (hδ : Tendsto δ (𝓝[>] (0:ℝ)) (𝓝 0))
    (M P : ℝ → ℕ → Option I → ℝ)
    (hM : ∀ v > 0, ∀ i, Tendsto (fun N => M v N i) atTop (𝓝 (Q v)))
    (hpert : ∀ v > 0, ∀ N i, |P v N i - M v N i| ≤ δ v)
    (hexit : ∀ v > 0, ∀ N, P v N none ≤ G * ∑ i, c i * P v N (some i)) :
    1 ≤ G * ∑ i, c i := by
  have hvol (v : ℝ) (hv : 0 < v) : Q v - δ v ≤ G * ∑ i, c i * (Q v + δ v) := by
    have hr : Tendsto (fun N => G * ∑ i, c i * (M v N (some i) + δ v)) atTop
        (𝓝 (G * ∑ i, c i * (Q v + δ v))) :=
      (tendsto_finsetSum _ (fun i _ => ((hM v hv (some i)).add_const (δ v)).const_mul (c i))).const_mul G
    refine le_of_tendsto_of_tendsto' ((hM v hv none).sub_const (δ v)) hr (fun N => ?_)
    have hl := (abs_le.mp (hpert v hv N none)).1
    calc
      M v N none - δ v ≤ P v N none := by linarith
      _ ≤ G * ∑ i, c i * P v N (some i) := hexit v hv N
      _ ≤ G * ∑ i, c i * (M v N (some i) + δ v) := by
        apply mul_le_mul_of_nonneg_left _ hG
        apply Finset.sum_le_sum
        intro i _
        have hh := (abs_le.mp (hpert v hv N (some i))).2
        exact mul_le_mul_of_nonneg_left (by linarith) (hc i)
  have hsum : Tendsto (fun v => G * ∑ i, c i * (Q v + δ v)) (𝓝[>] (0:ℝ))
      (𝓝 (G * ∑ i, c i * (m + 0))) :=
    (tendsto_finsetSum _ (fun i _ => (hQ.add hδ).const_mul (c i))).const_mul G
  have ht := le_of_tendsto_of_tendsto (hQ.sub hδ) hsum (by
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact hvol v hv)
  simp only [sub_zero, add_zero, ← Finset.sum_mul, ← mul_assoc] at ht
  apply le_of_mul_le_mul_right _ hm
  simpa only [one_mul] using ht

end TFIMCKG
