module

public import TFIMCKG.NewResults.Rods.PairTrace
public import TFIMCKG.NewResults.Rods.PairPhysical
public import TFIMCKG.NewResults.Rods.Pair
public import TFIMCKG.CriticalImaginaryTime
public import TFIMCKG.CriticalMeshAverage
public import TFIMCKG.ExteriorTiltedRegisterGapBridge

/-! Identify the physical joint law at times 1/2 and 0 by comparing the
two limits of each atom on the same even meshes. Appendix L.2.7, L5877. -/

public section
namespace TFIMCKG
open Filter NormedSpace MeasureTheory
open scoped Topology Matrix MatrixOrder Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

private theorem pairPin_trace {L : ℕ} (A : SpinCutMatrix (Site L))
    (y x : SpinConfig (Site L)) :
    (A * pairPin y * A * pairPin x).trace = A x y * A y x := by
  simp only [pairPin, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal, mul_ite, ite_mul]

private theorem pairPin_gibbs {L : ℕ} (Q : SpinCutMatrix (Site L)) (h : Q.IsHermitian)
    (y x : SpinConfig (Site L)) :
    (exp ((1 - 1/2 : ℝ) • (-Q)) * pairPin y *
      exp ((1/2 : ℝ) • (-Q)) * pairPin x).trace.re / partitionFunction Q =
      ‖CFC.sqrt (gibbsDensity Q h).matrix y x‖ ^ 2 := by
  rw [show (1-1/2 : ℝ) = 1/2 by norm_num, pairPin_trace, exterior_tilt_gibbs_sqrt_cfc]
  let A := gibbsWeight ((1/2 : ℝ) • Q)
  have hA : A.IsHermitian := (gibbsWeight_posDef _ (h.smul (by simp [IsSelfAdjoint]))).isHermitian
  have he : exp ((1/2 : ℝ) • (-Q)) = A := by rw [smul_neg]; rfl
  rw [he, show A x y = conj (A y x) from (hA.apply x y).symm, mul_comm,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change _ = ‖(Real.sqrt (partitionFunction Q))⁻¹ • A y x‖ ^ 2
  rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (partitionFunction_pos Q h).le, div_eq_mul_inv, mul_comm]

private theorem ceil_half_tendsto :
    Tendsto (fun m : ℕ => (⌈((m+1 : ℕ) : ℝ) * (1/2)⌉₊ : ℝ) * ((m : ℝ)+1)⁻¹)
      atTop (𝓝 (1/2)) := by
  have hinv : Tendsto (fun m : ℕ => ((m : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht := (criticalRightMeshTime_tendsto (u := 1/2) (by norm_num)).add hinv
  rw [add_zero] at ht
  refine ht.congr fun m => ?_
  have hc : 1 ≤ ⌈((m+1 : ℕ) : ℝ) * (1/2)⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  rw [criticalRightMeshTime, Nat.cast_sub hc, Nat.cast_one, sub_mul, one_mul,
    sub_add_cancel]

/-- The half-mesh trace of a pinned pair converges to its normalized
half-temperature weight squared, in the indicated order. -/
theorem pairMeshMean_tendsto_gibbs (L : ℕ) (b : Boundary) (K : ℝ) {g : ℝ}
    (hg : 0 < g) (y x : SpinConfig (Site L)) :
    let S := CFC.sqrt (gibbsDensity _ (hamiltonian_isHermitian L b K g)).matrix
    Tendsto (fun n => pairMeshMean L b K g n (fun u v => if u = y ∧ v = x then 1 else 0))
      atTop (𝓝 (‖S y x‖ ^ 2)) := by
  let k := fun m : ℕ => ⌈((m+1 : ℕ) : ℝ) * (1/2)⌉₊
  have hk (m : ℕ) : k m ≤ m+1 :=
    Nat.ceil_le.mpr (mul_le_of_le_one_right (by positivity) (by norm_num))
  have ht := tfimTrotter_twoInsertionTrace_tendsto L b K g (pairPin y) (pairPin x)
    k (1/2) hk ceil_half_tendsto
  rw [pairPin_gibbs _ (hamiltonian_isHermitian L b K g)] at ht
  have hn : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n+1; omega) tendsto_id
  refine (ht.comp hn).congr fun n => ?_
  have he : k (2*n+1) = n+1 := by
    unfold k
    rw [show ((2*n+1+1 : ℕ) : ℝ) * (1/2) = ((n+1 : ℕ) : ℝ) by push_cast; ring,
      Nat.ceil_natCast]
  simp only [Function.comp_apply, he, show 2*n+1+1-(n+1) = n+1 by omega]
  exact (pairMeshMean_eq_trace L b K hg n y x).symm

/-- The physical rod law at the half-period and origin agrees with the
two-slice Gibbs weight on all complex tests, including at negative K. -/
theorem tfim_rodPairLaw (L : ℕ) (b : Boundary) (K : ℝ) {g : ℝ}
    (hL : 0 < L) (hg : 0 < g) : TFIMRodPairLaw L b K g hg := by
  let μ := rodMeasure L b K ⟨g,hg.le⟩
  let t : OrderedUnitWorldlineTime := ⟨1/2, by norm_num⟩
  let T := fun ω : OrderedUnitRodArray (Site L) => (rodSnapshot t ω, rodSnapshot 0 ω)
  let _ : IsProbabilityMeasure μ := (rodHeatBathGap_characterization L b K g hL hg).1
  have ht : Measurable T := (measurable_rodSnapshot t).prodMk (measurable_rodSnapshot 0)
  unfold TFIMRodPairLaw
  intro S _ f
  let F := Function.uncurry f
  change (∫ ω, F (T ω) ∂μ) = _
  rw [← integral_map ht.aemeasurable (measurable_of_countable F).aestronglyMeasurable,
    integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have hm : (μ.map T).real {(y,x)} = ‖S y x‖^2 := by
    rw [map_measureReal_apply ht (measurableSet_singleton _),
      ← integral_indicator_one (ht (measurableSet_singleton _))]
    have he : (T ⁻¹' {(y,x)}).indicator (1 : OrderedUnitRodArray (Site L) → ℝ) =
        (fun ω => if rodSnapshot t ω = y ∧ rodSnapshot 0 ω = x then 1 else 0) := by
      funext ω
      simp [T, Set.indicator]
    rw [he]
    exact tendsto_nhds_unique (pairMeshMean_tendsto_rod L b K hL hg
      (fun u v => if u = y ∧ v = x then 1 else 0)) (pairMeshMean_tendsto_gibbs L b K hg y x)
  rw [hm, Complex.real_smul]
  rfl

end TFIMCKG
