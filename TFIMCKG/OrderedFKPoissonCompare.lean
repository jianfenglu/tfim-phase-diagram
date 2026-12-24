module

public import TFIMCKG.OrderedFKMeshMoments
public import TFIMCKG.OrderedMeshMarkedLaw
public import TFIMCKG.OrderedPoissonProductLaw

/-! Actual normalized finite-FK comparison with Poisson-cell occupancy.
The weight is the full random-cluster weight, not an unweighted estimate
or a bound on the Born seam alone. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Topology NNReal

variable {V E : Type*} [Fintype V] [Fintype E]

def graphMeshTrotterOpen (M : ℕ) (J : E → ℝ) (g : ℝ) (e : GraphFKEdge V E M) : ℝ :=
  1 - Real.exp (-2*graphFKCoupling M J g e)

def graphMeshPoissonOpen (M : ℕ) (J : E → ℝ) (g : ℝ) : GraphFKEdge V E M → ℝ
  | .inl (e,_) => poissonOccupied (2*J e/((M:ℝ)+1))
  | .inr _ => 1-poissonOccupied (g/((M:ℝ)+1))

omit [Fintype V] [Fintype E] in
theorem graphMeshTrotterOpen_temporal (M : ℕ) (J : E → ℝ) (g : ℝ) (hg : 0 < g)
    (x : GraphFKVertex V M) :
    graphMeshTrotterOpen M J g (.inr x) = 1-Real.tanh (g/((M:ℝ)+1)) := by
  have he := fkTrotterTemporalClosure (L := 1) (M := M) (b := .free) (K := 0) hg ((0,0),x.2)
  unfold graphMeshTrotterOpen
  congr 1
  simpa [graphFKCoupling,trotterTemporalIsing,fkTrotterCoupling] using he

private theorem graphMeshOpen_mismatch_tendsto (J : E → ℝ) (g : ℝ) (hg : 0 < g) :
    Tendsto (fun M : ℕ => ∑ e : GraphFKEdge V E M,
        |graphMeshTrotterOpen M J g e - graphMeshPoissonOpen M J g e|) atTop (𝓝 0) := by
  have he (M : ℕ) : (∑ e : GraphFKEdge V E M,
        |graphMeshTrotterOpen M J g e - graphMeshPoissonOpen M J g e|) =
      ∑ x : V, ∑ _ : Fin (M+1),
        |Real.tanh (g/((M:ℝ)+1)) - poissonOccupied (g/((M:ℝ)+1))| := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    have hs (e : E × Fin (M+1)) : graphMeshTrotterOpen M J g (.inl e : GraphFKEdge V E M) =
        graphMeshPoissonOpen M J g (.inl e : GraphFKEdge V E M) := by
      unfold graphMeshTrotterOpen graphMeshPoissonOpen
      change 1-Real.exp (-2*(J e.1/((M+1 : ℕ):ℝ))) = poissonOccupied (2*J e.1/((M:ℝ)+1))
      simpa only [Nat.cast_add,Nat.cast_one] using fkSpatialOpen_eq_poissonOccupied (J e.1) (M+1)
    simp_rw [hs,sub_self,abs_zero,Finset.sum_const_zero,zero_add,graphMeshTrotterOpen_temporal _ _ _ hg]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr (by ext; simp)
    intro x _
    apply Finset.sum_congr rfl
    intro t _
    dsimp [graphMeshPoissonOpen]
    rw [show 1-Real.tanh (g/((M:ℝ)+1)) - (1-poissonOccupied (g/((M:ℝ)+1))) =
      -(Real.tanh (g/((M:ℝ)+1)) - poissonOccupied (g/((M:ℝ)+1))) by ring,abs_neg]
  simp_rw [he]
  exact fkDeathRate_finite_domain_defect_tendsto (fun _ : V => g)

def graphMeshReweightedMean (M : ℕ) (src dst : E → V) (p : GraphFKEdge V E M → ℝ)
    (f : (GraphFKEdge V E M → Bool) → ℝ) : ℝ := by
  classical
  exact (∑ a, bernoulliProductMass p a * ((2:ℝ)^graphMeshClusters M src dst a * f a)) /
    (∑ a, bernoulliProductMass p a * (2:ℝ)^graphMeshClusters M src dst a)

theorem graphMeshTrotterMean_eq_fkFreeAverage (M : ℕ) (src dst : E → V)
    (J : E → ℝ) (g : ℝ) (f : (GraphFKEdge V E M → Bool) → ℝ) :
    graphMeshReweightedMean M src dst (graphMeshTrotterOpen M J g) f =
      fkFreeAverage (graphFKSrc src) (graphFKDst dst) (graphFKCoupling M J g) f := by
  have he (a : GraphFKEdge V E M → Bool) :
      bernoulliProductMass (graphMeshTrotterOpen M J g) a = fkBondWeight (graphFKCoupling M J g) a := by
    unfold bernoulliProductMass fkBondWeight
    apply Finset.prod_congr rfl
    intro e _
    cases a e <;> simp [graphMeshTrotterOpen,bernoulliBitMass]
  simp only [graphMeshReweightedMean,fkFreeAverage,fkFreePartition,fkFreeBondMarginal,
    fkFreeBondWeight_eq_two_pow_clusters,graphMeshClusters,he]
  congr 1
  · apply Finset.sum_congr (by ext; simp)
    intro a _
    ring
  · apply Finset.sum_congr (by ext; simp)
    intro a _
    ring

private theorem abs_weightedRatio_sub_le (a b z w : ℝ) (hz : 1 ≤ z) (hw : 1 ≤ w) (hb : |b| ≤ w) :
    |a/z - b/w| ≤ |a-b|+|z-w| := by
  have hzp : 0 < z := by linarith
  have hwp : 0 < w := by linarith
  have he : a/z - b/w = (a-b)/z + (b/w)*((w-z)/z) := by
    field_simp [hzp.ne',hwp.ne']
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos hzp]
    exact div_le_self (abs_nonneg _) hz
  · rw [abs_mul,abs_div,abs_div,abs_of_pos hzp,abs_of_pos hwp,abs_sub_comm w z]
    have h₁ : |b| / w ≤ 1 := (div_le_one hwp).mpr hb
    have h₂ : |z-w| / z ≤ |z-w| := div_le_self (abs_nonneg _) hz
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans (by simpa using h₂)

set_option maxHeartbeats 1200000 in
/-- Fixed-volume normalized comparison against the independent Poisson
cell occupancy law subsequently tilted by the same exact FK cluster
weight. The observable may vary arbitrarily with the mesh (crossings
and moving-time endpoints are included). -/
theorem graphMesh_fk_expectation_poisson_comparison (src dst : E → V)
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 < g)
    (f : (M : ℕ) → (GraphFKEdge V E M → Bool) → ℝ) (hf : ∀ M a, |f M a| ≤ 1) :
    Tendsto (fun M : ℕ =>
      |fkFreeAverage (graphFKSrc src) (graphFKDst dst) (graphFKCoupling M J g) (f M) -
        graphMeshReweightedMean M src dst (graphMeshPoissonOpen M J g) (f M)|) atTop (𝓝 0) := by
  classical
  let p (M : ℕ) : GraphFKEdge V E M → ℝ := graphMeshTrotterOpen M J g
  let q (M : ℕ) : GraphFKEdge V E M → ℝ := graphMeshPoissonOpen M J g
  let B := (Fintype.card V : ℝ) * g
  let C := (4:ℝ)^Fintype.card V * Real.exp (3 * (B+1))
  have hp (M : ℕ) (e : GraphFKEdge V E M) : p M e ∈ Set.Icc (0:ℝ) 1 := by
    unfold p graphMeshTrotterOpen
    have h := poissonOccupied_mem_Icc (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (graphFKCoupling_nonneg M J g hg hJ e))
    simpa only [poissonOccupied,neg_mul] using h
  have hq (M : ℕ) (e : GraphFKEdge V E M) : q M e ∈ Set.Icc (0:ℝ) 1 := by
    rcases e with ⟨e,t⟩|z
    · exact poissonOccupied_mem_Icc (div_nonneg (mul_nonneg (by norm_num) (hJ e)) (by positivity))
    · have h := poissonOccupied_mem_Icc (div_nonneg hg.le (show (0:ℝ) ≤ (M:ℝ)+1 by positivity))
      exact ⟨by dsimp [q,graphMeshPoissonOpen]; linarith [h.2],
        by dsimp [q,graphMeshPoissonOpen]; linarith [h.1]⟩
  let δ := fun M => ∑ e, |p M e - q M e|
  have hδ : Tendsto δ atTop (𝓝 0) := graphMeshOpen_mismatch_tendsto (V := V) J g hg
  have hqt (M : ℕ) : (∑ z : GraphFKVertex V M, (1-q M (.inr z))) ≤ B := by
    have h : poissonOccupied (g/((M:ℝ)+1)) ≤ g/((M:ℝ)+1) := by
      unfold poissonOccupied
      linarith [Real.add_one_le_exp (-(g/((M:ℝ)+1)))]
    calc
      _ ≤ ∑ _ : GraphFKVertex V M, g/((M:ℝ)+1) := by
        apply Finset.sum_le_sum
        intro z _
        dsimp [q,graphMeshPoissonOpen]
        simpa using h
      _ = B := by
        simp [B,nsmul_eq_mul,Fintype.card_prod]
        field_simp
  have hpt (M : ℕ) : (∑ z : GraphFKVertex V M, (1-p M (.inr z))) ≤ B+δ M := by
    calc
      _ ≤ ∑ z : GraphFKVertex V M, ((1-q M (.inr z)) + |p M (.inr z)-q M (.inr z)|) := by
        apply Finset.sum_le_sum
        intro z _
        linarith [neg_abs_le (p M (.inr z)-q M (.inr z))]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        apply add_le_add (hqt M)
        unfold δ
        rw [Fintype.sum_sum_type]
        exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlimit : Tendsto (fun M => Real.sqrt (δ M) * (4*Real.sqrt C)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hδ).mul_const (4*Real.sqrt C)
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hlimit
  filter_upwards [hδ.eventually_lt_const (show (0:ℝ) < 1 by norm_num)] with M hM
  rw [← graphMeshTrotterMean_eq_fkFreeAverage M src dst J g]
  let W (a : GraphFKEdge V E M → Bool) : ℝ := (2:ℝ)^graphMeshClusters M src dst a
  let Z (r : GraphFKEdge V E M → ℝ) := ∑ a, bernoulliProductMass r a * W a
  let F (r : GraphFKEdge V E M → ℝ) := ∑ a, bernoulliProductMass r a * (W a * f M a)
  let K (r : GraphFKEdge V E M → ℝ) := ∑ a, bernoulliProductMass r a * (W a)^2
  have hZ (r : GraphFKEdge V E M → ℝ) (hr : ∀ e, r e ∈ Set.Icc (0:ℝ) 1) : 1 ≤ Z r := by
    have ht : (∑ a : GraphFKEdge V E M → Bool, bernoulliProductMass r a) = 1 := by
      convert bernoulliProduct_totalMass r using 1
      apply Finset.sum_congr (by ext; simp)
      intro e _
      rfl
    rw [← ht]
    unfold Z
    apply Finset.sum_le_sum
    intro a _
    exact le_mul_of_one_le_right (bernoulliProductMass_nonneg r hr a) (one_le_pow₀ (by norm_num))
  have hF (r : GraphFKEdge V E M → ℝ) (hr : ∀ e, r e ∈ Set.Icc (0:ℝ) 1) : |F r| ≤ Z r := by
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    apply Finset.sum_le_sum
    intro a _
    rw [abs_mul,abs_of_nonneg (bernoulliProductMass_nonneg r hr a),abs_mul,
      abs_of_nonneg (show 0 ≤ W a by dsimp [W]; positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by dsimp [W]; positivity) (hf M a))
      (bernoulliProductMass_nonneg r hr a)
  have hK (r : GraphFKEdge V E M → ℝ) (hr : ∀ e, r e ∈ Set.Icc (0:ℝ) 1)
      (hb : (∑ z : GraphFKVertex V M, (1-r (.inr z))) ≤ B+1) : K r ≤ C := by
    refine (graphMesh_cluster_weight_sq_mean_le M src dst r hr).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    linarith
  have hKp := hK (p M) (hp M) ((hpt M).trans (by linarith))
  have hKq := hK (q M) (hq M) ((hqt M).trans (by linarith))
  have hL (r : GraphFKEdge V E M → ℝ) (hr : ∀ e, r e ∈ Set.Icc (0:ℝ) 1) :
      (∑ a, bernoulliProductMass r a * (W a*f M a)^2) ≤ K r := by
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (bernoulliProductMass_nonneg r hr a)
    rw [mul_pow]
    apply mul_le_of_le_one_right (sq_nonneg _)
    nlinarith [sq_abs (f M a),abs_nonneg (f M a),hf M a]
  have hdiff (l : (GraphFKEdge V E M → Bool) → ℝ)
      (hLp : (∑ a, bernoulliProductMass (p M) a * (l a)^2) ≤ C)
      (hLq : (∑ a, bernoulliProductMass (q M) a * (l a)^2) ≤ C) :
      |(∑ a, bernoulliProductMass (p M) a * l a) - ∑ a, bernoulliProductMass (q M) a * l a| ≤
        Real.sqrt (δ M)*(2*Real.sqrt C) := by
    have hm :=
      bernoulliProduct_weighted_comparison (p M) (q M) (hp M) (hq M) l
    have hm' : |(∑ a, bernoulliProductMass (p M) a * l a) - ∑ a, bernoulliProductMass (q M) a * l a| ≤
        Real.sqrt (δ M) *
          (Real.sqrt (∑ a, bernoulliProductMass (p M) a * (l a)^2) +
           Real.sqrt (∑ a, bernoulliProductMass (q M) a * (l a)^2)) := by
      convert hm using 3
      all_goals
        first
        | apply Finset.sum_congr (by ext a; simp)
          intro a _
          rfl
        | apply congrArg Real.sqrt
          apply Finset.sum_congr (by ext a; simp)
          intro a _
          rfl
    refine hm'.trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    linarith [Real.sqrt_le_sqrt hLp,Real.sqrt_le_sqrt hLq]
  have hdiffF := hdiff (fun a => W a*f M a) ((hL _ (hp M)).trans hKp) ((hL _ (hq M)).trans hKq)
  have hdiffZ := hdiff W hKp hKq
  change |F (p M)/Z (p M)-F (q M)/Z (q M)| ≤ _
  exact (abs_weightedRatio_sub_le _ _ _ _ (hZ _ (hp M)) (hZ _ (hq M)) (hF _ (hq M))).trans (by
    linarith [hdiffF,hdiffZ])

/-- Actual underlying independent Poisson counts, with their spatial and
temporal rates on the same finite interval. Each ghost edge is another
spatial rate and is thresholded in the same way. -/
def graphPoissonCellRate (M : ℕ) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g : ℝ) (hg : 0 ≤ g) :
    GraphFKEdge V E M → ℝ≥0
  | .inl (e,_) => ⟨2*J e/((M:ℝ)+1),div_nonneg (mul_nonneg (by norm_num) (hJ e)) (by positivity)⟩
  | .inr _ => ⟨g/((M:ℝ)+1),div_nonneg hg (by positivity)⟩

def graphPoissonCellIsDeath (M : ℕ) : GraphFKEdge V E M → Bool
  | .inl _ => false
  | .inr _ => true

/-- Exact base-law identity for the Poisson-cell law used above. This
checks the entire density on each configuration, not only its marginals. -/
theorem graphPoisson_configMass_eq_baseWeight (M : ℕ) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (g : ℝ) (hg : 0 ≤ g) (a : GraphFKEdge V E M → Bool) :
    (Measure.pi (fun e => poissonMeasure (graphPoissonCellRate M J hJ g hg e))).real
        {n : GraphFKEdge V E M → ℕ |
          ∀ e, markedCellOpen (graphPoissonCellIsDeath M e) (n e) = a e} =
      bernoulliProductMass (graphMeshPoissonOpen M J g) a := by
  rw [poissonProduct_markedConfiguration]
  congr 1
  funext e
  rcases e with ⟨e,t⟩|z <;> rfl

end TFIMCKG
