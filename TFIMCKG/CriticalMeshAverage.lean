module
public import TFIMCKG.CriticalMeshTime
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact unit-time averaging of the rounded mesh slices, including the
periodic seam and with no missing endpoint cell. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Topology Interval BigOperators

def criticalRightMeshTime (N : ℕ) (u : ℝ) : ℕ := ⌈(N : ℝ) * u⌉₊ - 1

theorem criticalRightMeshTime_eq_on_cell {N k : ℕ} (hN : 0 < N)
    {u : ℝ} (hu : u ∈ Set.Ioc ((k : ℝ) / N) (((k+1 : ℕ) : ℝ) / N)) :
    criticalRightMeshTime N u = k := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : (k : ℝ) < (N : ℝ) * u := by
    rw [mul_comm]
    exact (div_lt_iff₀ hpos).mp hu.1
  have hr : (N : ℝ) * u ≤ ((k+1 : ℕ) : ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ hpos).mp hu.2
  have hceil : ⌈(N : ℝ) * u⌉₊ = k+1 :=
    Nat.le_antisymm (Nat.ceil_le.mpr hr) (Nat.lt_ceil.mpr hl)
  simp [criticalRightMeshTime, hceil]

theorem criticalRightMeshTime_measurable (N : ℕ) : Measurable (criticalRightMeshTime N) := by
  unfold criticalRightMeshTime
  exact (Nat.measurable_ceil.comp (measurable_const.mul measurable_id)).sub_const _

theorem criticalRightMeshTime_le {u : ℝ} (hu : u ≤ 1) (n : ℕ) :
    criticalRightMeshTime (n+1) u ≤ n+1 := by
  unfold criticalRightMeshTime
  exact (Nat.sub_le _ _).trans <| Nat.ceil_le.2 <| by
    exact mul_le_of_le_one_right (by positivity) hu

theorem criticalRightMeshTime_tendsto {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ => (criticalRightMeshTime (n+1) u : ℝ) * ((n : ℝ)+1)⁻¹)
      atTop (𝓝 u) := by
  rcases hu.eq_or_lt with h | h
  · simp [← h, criticalRightMeshTime]
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hinv
  have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
  let x : ℝ := ((n : ℝ)+1)*u
  have hx : 0 < x := mul_pos hn h
  have hc : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr hx
  have h0 : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x := by
    exact Nat.lt_ceil.mp (by omega)
  have h1 := Nat.le_ceil x
  have he : (criticalRightMeshTime (n+1) u : ℝ) * ((n : ℝ)+1)⁻¹ - u =
      (((⌈x⌉₊ - 1 : ℕ) : ℝ) - x) * ((n : ℝ)+1)⁻¹ := by
    unfold criticalRightMeshTime
    push_cast
    dsimp [x]
    field_simp
  rw [Real.norm_eq_abs, he, abs_mul, abs_inv, abs_of_pos hn,
    abs_of_nonpos (sub_nonpos.mpr h0.le)]
  apply (mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hn.le)).trans_eq (one_mul _)
  rw [Nat.cast_sub hc, Nat.cast_one]
  linarith

/-- The mesh average is exactly the integral of its rounded step process. -/
theorem criticalRightMeshTime_integral {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) :
    (∫ u in (0 : ℝ)..1, f (criticalRightMeshTime N u)) =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, f j := by
  let a : ℕ → ℝ := fun j => (j : ℝ) / N
  let F : ℝ → ℝ := f ∘ criticalRightMeshTime N
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hmono : Monotone a := fun j k hj => div_le_div_of_nonneg_right (by exact_mod_cast hj) hp.le
  have he (k : ℕ) (u : ℝ) (hu : u ∈ Set.Ioc (a k) (a (k+1))) : F u = f k :=
    congrArg f (criticalRightMeshTime_eq_on_cell hN hu)
  have heq (k : ℕ) : F =ᵐ[volume.restrict (Set.uIoc (a k) (a (k+1)))] fun _ => f k := by
    rw [Set.uIoc_of_le (hmono (Nat.le_succ k))]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (he k))
  have hi (k : ℕ) : IntervalIntegrable F volume (a k) (a (k+1)) :=
    intervalIntegrable_const.congr (by
      rw [Set.uIoc_of_le (hmono (Nat.le_succ k))]
      exact fun u hu => (he k u hu).symm)
  have hci (k : ℕ) : (∫ u in a k..a (k+1), F u) = (N : ℝ)⁻¹ * f k := by
    rw [intervalIntegral.integral_congr_ae_restrict (heq k), intervalIntegral.integral_const]
    have hdiff : a (k+1) - a k = (N : ℝ)⁻¹ := by dsimp [a]; push_cast; ring
    rw [hdiff, smul_eq_mul]
  have h₀ : a 0 = 0 := by simp [a]
  have h₁ : a N = 1 := by simp [a, hp.ne']
  change (∫ u in (0 : ℝ)..1, F u) = _
  rw [← h₀, ← h₁, ← intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hi k)]
  simp_rw [hci, Finset.mul_sum]

/-- A uniformly bounded moving-mesh correlation limit identifies the limit
of the discrete time averages. Only pointwise limits at interior times
are needed, so the seam value may be assigned arbitrarily. -/
theorem criticalMeshAverage_tendsto (f : ℕ → ℕ → ℝ) (c : ℝ → ℝ) (M : ℝ)
    (hM : ∀ n j, j < n+1 → ‖f n j‖ ≤ M)
    (hc : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => f n (criticalRightMeshTime (n+1) u)) atTop (𝓝 (c u))) :
    Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹ * ∑ j ∈ Finset.range (n+1), f n j)
      atTop (𝓝 (∫ u in (0 : ℝ)..1, c u)) := by
  have hdom (n : ℕ) {u : ℝ} (hu : u ∈ Set.uIoc (0 : ℝ) 1) :
      ‖f n (criticalRightMeshTime (n+1) u)‖ ≤ M := by
    rw [Set.uIoc_of_le (by norm_num)] at hu
    apply hM
    have hceil : ⌈((n+1 : ℕ) : ℝ) * u⌉₊ ≤ n+1 :=
      Nat.ceil_le.2 (mul_le_of_le_one_right (by positivity) hu.2)
    unfold criticalRightMeshTime
    omega
  have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (0:ℝ)) (b := 1)
    (F := fun n u => f n (criticalRightMeshTime (n+1) u)) (f := c) (l := atTop)
    (fun _ => M)
    (Eventually.of_forall fun n => ((measurable_of_countable (f n)).comp
      (criticalRightMeshTime_measurable (n+1))).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun _u hu => hdom n hu)
    intervalIntegrable_const (Eventually.of_forall fun u hu =>
      hc u (by simpa only [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hu))
  refine ht.congr fun n => ?_
  simpa using criticalRightMeshTime_integral (Nat.succ_pos n) (f n)

end TFIMCKG
