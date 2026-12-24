module

public import TFIMCKG.OrderedPinnedSeam
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Surface-order pinning bound with an entirely physical static hypothesis. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Topology BigOperators Classical

private theorem pinColsDisj {L : ℕ} (M : ℕ) {lo hi : Finset (Site L)} (hd : Disjoint lo hi) :
    Disjoint (fkPinColumns M lo) (fkPinColumns M hi) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨x,t⟩ hx hy
  exact Finset.disjoint_left.mp hd (show x ∈ lo by simpa [fkPinColumns] using hx)
    (by simpa [fkPinColumns] using hy)

/-- Continuous variation of an observable in finite pinned spin systems:
only continuity of the actual edge couplings and compatibility of the pins
are required. -/
theorem continuous_fkPinnedExpectation {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (lo hi : Finset V) (hd : Disjoint lo hi) (v : Bool)
    (F : (V → Bool) → ℝ) (J : ℝ → E → ℝ) (hc : ∀ e, Continuous (fun k => J k e)) :
    Continuous (fun k => fkPinnedExpectation src dst lo hi (J k) v F) := by
  have hw (s : V → Bool) : Continuous (fun k => fkSpinWeight src dst (J k) s) := by
    unfold fkSpinWeight
    apply continuous_finsetProd
    intro e _
    exact (((hc e).mul continuous_const).mul continuous_const).rexp
  unfold fkPinnedExpectation
  apply Continuous.div
  · apply continuous_finsetSum
    intro s _
    split_ifs <;> first | exact continuous_const.mul (hw s) | exact continuous_const
  · unfold fkPinnedSpinPartition
    apply continuous_finsetSum
    intro s _
    split_ifs <;> first | exact hw s | exact continuous_const
  · intro k
    exact (fkPinnedSpinPartition_pos_of_disjoint _ _ _ _ hd _ v).ne'

private theorem pinMeshMean_continuous (L M : ℕ) (b : Boundary) (g : ℝ) (lo hi : Finset (Site L))
    (hd : Disjoint lo hi) (v : Bool) :
    Continuous (fun k : ℝ => fkPinMeshMean L M b k g lo hi v) := by
  apply continuous_fkPinnedExpectation _ _ _ _ (pinColsDisj M hd)
  rintro (e|e)
  · exact continuous_id.div_const _
  · exact continuous_const

/-- A physical static input throughout a coupling interval forces
surface-order suppression of the mixed-pin quantum partition function.
No Trotter uniformity, path-law assertion, or interface bound is assumed.
The magnetization lower bound concerns the physical matching-pin Gibbs
state only. -/
theorem tfimPinnedPartitionRatio_le_exp_of_quantumMag (H : ℕ) (g : ℝ) (hg : 0 < g)
    {k₀ k₁ : ℝ} (hk₀ : 0 ≤ k₀) (hk : k₀ ≤ k₁) (lo hi : Finset (Site (H+2)))
    (hd : Disjoint lo hi) (hbot : squarePinBottom H ⊆ lo) (htop : squarePinTop H ⊆ hi)
    (m : ℝ) (hm : 0 < m)
    (hmag : ∀ k ∈ Set.Icc k₀ k₁, ∀ x : Site (H+2),
      m < tfimPinnedQuantumMean (H+2) .free k g lo hi true (fun s => spin (s x))) :
    tfimPinnedPartition (H+2) .free k₁ g lo hi false / tfimPinnedPartition (H+2) .free k₁ g lo hi true ≤
      Real.exp (-(2*((H:ℝ)+2)*m^2*(k₁-k₀))) := by
  let C := 2*((H:ℝ)+2)*m^2
  let P := fun (k : ℝ) v => tfimPinnedPartition (H+2) .free k g lo hi v
  let D := fun (M : ℕ) (k : ℝ) => fkPinMeshMean (H+2) M .free k g lo hi true -
    fkPinMeshMean (H+2) M .free k g lo hi false
  let q := fun k => tfimPinnedQuantumMean (H+2) .free k g lo hi true (bondSum .free) -
    tfimPinnedQuantumMean (H+2) .free k g lo hi false (bondSum .free)
  let debt := fun M k => max (0:ℝ) (C - D M k)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hP (k : ℝ) (v : Bool) : 0 < P k v := tfimPinnedPartition_pos _ _ _ _ _ _ hd _
  have hcont (M : ℕ) : Continuous (D M) := (pinMeshMean_continuous _ _ _ _ _ _ hd true).sub
    (pinMeshMean_continuous _ _ _ _ _ _ hd false)
  have hdebtcont (M : ℕ) : Continuous (debt M) := continuous_const.max (continuous_const.sub (hcont M))
  have hnn (M : ℕ) (k : ℝ) (hk' : 0 ≤ k) : 0 ≤ D M k := by
    dsimp only [D,fkPinMeshMean]
    simp_rw [← fkDirectionalEnergy_spatial_eq_sliceAverage]
    apply sub_nonneg.mpr
    apply fkPinned_directionalEnergy_mono _ _ _ _ (pinColsDisj M hd)
      _ _ (fkTrotterCoupling_nonneg hk' hg)
    rintro (i|i) <;> simp [fkTrotterSpatialDirection]; positivity
  have hqd (k : ℝ) : Tendsto (fun M => D M k) atTop (𝓝 (q k)) :=
    (fkPinMeshMean_tendsto _ _ _ _ hg _ _ hd true).sub (fkPinMeshMean_tendsto _ _ _ _ hg _ _ hd false)
  have hu : Set.uIoc k₀ k₁ ⊆ Set.Icc k₀ k₁ := by rw [Set.uIoc_of_le hk]; exact Set.Ioc_subset_Icc_self
  have hz : Tendsto (fun M : ℕ => ∫ k in k₀..k₁, debt M k) atTop (𝓝 0) := by
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := k₀) (b := k₁) (F := debt) (f := fun _ => (0 : ℝ)) (l := atTop)
      (fun _ => C) (Eventually.of_forall fun M => (hdebtcont M).aestronglyMeasurable)
      (Eventually.of_forall fun M => Filter.Eventually.of_forall fun k hx => ?_)
      intervalIntegrable_const (Filter.Eventually.of_forall fun k hx => ?_)
    · simpa using h
    · rw [Real.norm_of_nonneg (le_max_left _ _ : (0:ℝ) ≤ debt M k)]
      exact max_le hC (sub_le_self _ (hnn M k (hk₀.trans (hu hx).1)))
    · have hq : C ≤ q k := tfimPinnedQuantumMean_sub_ge_width H k g (hk₀.trans (hu hx).1) hg lo hi hd
          hbot htop m hm (hmag k (hu hx))
      have hlim : Tendsto (fun M : ℕ => max (0:ℝ) (C-D M k)) atTop (𝓝 (max 0 (C-q k))) :=
        tendsto_const_nhds.max (tendsto_const_nhds.sub (hqd k))
      simpa only [max_eq_left (sub_nonpos.mpr hq)] using hlim
  have hmain := integral_fkPinMeshMean_sub_tendsto_quantumLogRatio (H+2) .free g hg lo hi hd k₀ k₁
  have hdiff : C*(k₁-k₀) ≤ Real.log (P k₁ true / P k₁ false) - Real.log (P k₀ true / P k₀ false) := by
    have htotal : Tendsto (fun M : ℕ => (∫ k in k₀..k₁, D M k) + ∫ k in k₀..k₁, debt M k) atTop
        (𝓝 (Real.log (P k₁ true / P k₁ false) - Real.log (P k₀ true / P k₀ false))) := by
      simpa only [add_zero, Pi.add_def] using hmain.add hz
    apply ge_of_tendsto htotal
    apply Eventually.of_forall
    intro M
    rw [← intervalIntegral.integral_add ((hcont M).intervalIntegrable _ _) ((hdebtcont M).intervalIntegrable _ _)]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hk
      (f := fun _ => C) (g := fun k => D M k + debt M k) intervalIntegrable_const
      (((hcont M).add (hdebtcont M)).intervalIntegrable _ _)
      (fun k _ => by dsimp only [debt]; linarith [le_max_right (0:ℝ) (C - D M k)])
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  have hbase := (tfimPinnedPartitionRatio_mem_Icc (H+2) .free k₀ g hk₀ hg lo hi hd).2
  change P k₀ false / P k₀ true ≤ 1 at hbase
  have hlog₀ := Real.log_nonneg ((one_le_div (hP _ _)).mpr ((div_le_one (hP _ _)).mp hbase))
  change P k₁ false / P k₁ true ≤ Real.exp (-(C*(k₁-k₀)))
  rw [← Real.log_le_iff_le_exp (div_pos (hP _ _) (hP _ _)), Real.log_div (hP k₁ false).ne' (hP k₁ true).ne']
  rw [Real.log_div (hP k₁ true).ne' (hP k₁ false).ne'] at hdiff
  linarith

end TFIMCKG
