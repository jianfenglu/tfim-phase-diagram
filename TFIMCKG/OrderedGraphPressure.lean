module

public import TFIMCKG.OrderedGraphTrotter

/-! Quantitative pinned pressure from edge-disjoint columns on a general
finite spatial graph. No continuum limit in the spatial variables is used. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter MeasureTheory
open scoped Topology BigOperators Classical

variable {V E : Type*} [Fintype V] [Fintype E]

def graphFKDirection (M : ℕ) (D : E → ℝ) : GraphFKEdge V E M → ℝ
  | .inl (e,_) => D e / ((M+1 : ℕ) : ℝ)
  | .inr _ => 0

omit [Fintype V] [Fintype E] in
private theorem graphFKCoupling_affine (M : ℕ) (D : E → ℝ) (k g : ℝ) :
    graphFKCoupling (V := V) M (fun e => k * D e) g =
      fun e => graphFKCoupling M (fun _ => 0) g e + k * graphFKDirection M D e := by
  funext e
  rcases e with e|e
  · simp [graphFKCoupling, graphFKDirection, mul_div_assoc]
  · simp [graphFKCoupling, graphFKDirection]

def graphFKMean (src dst : E → V) (D : E → ℝ) (M : ℕ) (k g : ℝ)
    (lo hi : Finset V) (v : Bool) : ℝ :=
  fkPinnedExpectation (graphFKSrc src) (graphFKDst dst) (graphPinColumns M lo) (graphPinColumns M hi)
    (graphFKCoupling M (fun e => k * D e) g) v
    (fkDirectionalEnergy (graphFKSrc src) (graphFKDst dst) (graphFKDirection M D))

private theorem graphFKMean_continuous (src dst : E → V) (D : E → ℝ) (M : ℕ) (g : ℝ)
    (lo hi : Finset V) (hd : Disjoint lo hi) (v : Bool) :
    Continuous (fun k : ℝ => graphFKMean src dst D M k g lo hi v) := by
  apply continuous_fkPinnedExpectation _ _ _ _ (graphPinColumns_disjoint M hd)
  intro e
  simp_rw [graphFKCoupling_affine]
  exact continuous_const.add (continuous_id.mul continuous_const)

private def graphFKLogRatio (src dst : E → V) (D : E → ℝ) (M : ℕ) (k g : ℝ)
    (lo hi : Finset V) : ℝ :=
  let P := fun v => fkPinnedSpinPartition (graphFKSrc src) (graphFKDst dst) (graphPinColumns M lo)
    (graphPinColumns M hi) (graphFKCoupling M (fun e => k*D e) g) v
  Real.log (P true / P false)

private theorem hasDerivAt_graphFKLogRatio (src dst : E → V) (D : E → ℝ) (M : ℕ) (k g : ℝ)
    (lo hi : Finset V) (hd : Disjoint lo hi) :
    HasDerivAt (fun k => graphFKLogRatio src dst D M k g lo hi)
      (graphFKMean src dst D M k g lo hi true - graphFKMean src dst D M k g lo hi false) k := by
  unfold graphFKLogRatio graphFKMean
  simp_rw [graphFKCoupling_affine]
  exact hasDerivAt_fkPinnedLogRatio _ _ _ _ (graphPinColumns_disjoint M hd) _ _ _

private theorem graphFKLogRatio_tendsto (src dst : E → V) (D : E → ℝ) (k g : ℝ)
    (hg : 0 < g) (lo hi : Finset V) (hd : Disjoint lo hi) :
    Tendsto (fun M => graphFKLogRatio src dst D M k g lo hi) atTop
      (𝓝 (Real.log (graphPinnedPartition src dst (fun e => k*D e) g lo hi true /
        graphPinnedPartition src dst (fun e => k*D e) g lo hi false))) := by
  have hp (v : Bool) := graphPinnedPartition_pos src dst (fun e => k*D e) g lo hi hd v
  have h := (graphPinnedSpinPartition_tendsto src dst (fun e => k*D e) g hg lo hi hd true).div
    (graphPinnedSpinPartition_tendsto src dst (fun e => k*D e) g hg lo hi hd false) (hp false).ne'
  apply (h.log (div_ne_zero (hp true).ne' (hp false).ne')).congr
  intro M
  unfold graphFKLogRatio
  rw [Pi.div_apply, mul_div_mul_left _ _ (pow_ne_zero _ (graphTransferConstant_pos V M g).ne')]

private theorem integral_graphFKMean_sub_tendsto (src dst : E → V) (D : E → ℝ) (g : ℝ)
    (hg : 0 < g) (lo hi : Finset V) (hd : Disjoint lo hi) (a b : ℝ) :
    let P := fun (k : ℝ) (v : Bool) => graphPinnedPartition src dst (fun e => k*D e) g lo hi v
    Tendsto (fun M => ∫ k in a..b,
      graphFKMean src dst D M k g lo hi true - graphFKMean src dst D M k g lo hi false) atTop
      (𝓝 (Real.log (P b true / P b false) - Real.log (P a true / P a false))) := by
  dsimp only
  apply ((graphFKLogRatio_tendsto src dst D b g hg lo hi hd).sub
    (graphFKLogRatio_tendsto src dst D a g hg lo hi hd)).congr
  intro M
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun k _ => hasDerivAt_graphFKLogRatio src dst D M k g lo hi hd)
    (((graphFKMean_continuous src dst D M g lo hi hd true).sub
      (graphFKMean_continuous src dst D M g lo hi hd false)).intervalIntegrable _ _)

private theorem graphDirectionalEnergy_slice (src dst : E → V) (D : E → ℝ) (M : ℕ)
    (s : GraphFKVertex V M → Bool) :
    fkDirectionalEnergy (graphFKSrc src) (graphFKDst dst) (graphFKDirection M D) s =
      (∑ t : Fin (M+1), graphBondEnergy src dst D (fun x => s (x,t))) / ((M : ℝ)+1) := by
  unfold fkDirectionalEnergy graphBondEnergy
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [graphFKDirection, graphFKSrc, graphFKDst, zero_mul, Finset.sum_const_zero, add_zero,
    Nat.cast_add, Nat.cast_one]
  rw [div_eq_inv_mul, Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem graphPinned_average {I : Type*} [Fintype I]
    (src dst : E → V) (J : E → ℝ) (lo hi : Finset V) (v : Bool) (F : I → SpinConfig V → ℝ) (n : ℝ) :
    fkPinnedExpectation src dst lo hi J v (fun s => (∑ t, F t s)/n) =
      (∑ t, fkPinnedExpectation src dst lo hi J v (F t))/n := by
  unfold fkPinnedExpectation
  rw [← Finset.sum_div, div_right_comm, Finset.sum_comm]
  congr 1
  conv_rhs => rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : fkPins lo hi v s
  · simp only [ite_eq_left hs, Finset.sum_mul, div_mul_eq_mul_div]
  · simp [hs]

theorem graphFKMean_tendsto (src dst : E → V) (D : E → ℝ) (k g : ℝ)
    (hg : 0 < g) (lo hi : Finset V) (hd : Disjoint lo hi) (v : Bool) :
    Tendsto (fun M => graphFKMean src dst D M k g lo hi v) atTop
      (𝓝 (graphPinnedQuantumMean src dst (fun e => k*D e) g lo hi v (graphBondEnergy src dst D))) := by
  have heq (M : ℕ) : graphFKMean src dst D M k g lo hi v =
      fkPinnedExpectation (graphFKSrc src) (graphFKDst dst) (graphPinColumns M lo) (graphPinColumns M hi)
        (graphFKCoupling M (fun e => k*D e) g) v
        (fun s => graphBondEnergy src dst D (fun x => s (x,0))) := by
    unfold graphFKMean
    rw [show fkDirectionalEnergy (graphFKSrc src) (graphFKDst dst) (graphFKDirection M D) =
      (fun s : GraphFKVertex V M → Bool => (∑ t : Fin (M+1),
        graphBondEnergy src dst D (fun x => s (x,t))) / ((M : ℝ)+1)) from funext (graphDirectionalEnergy_slice src dst D M)]
    rw [graphPinned_average]
    simp_rw [graphFKExpectation_eq_transfer src dst (fun e => k * D e) g hg M lo hi v (graphBondEnergy src dst D)]
    simp [nsmul_eq_mul, (show (M:ℝ)+1 ≠ 0 by positivity), mul_div_cancel_left₀]
  simp_rw [heq]
  exact graphFKExpectation_tendsto_quantumMean src dst (fun e => k*D e) g hg lo hi hd v
    (graphBondEnergy src dst D) (fun _ => 0)

private theorem graphFKMean_sub_nonneg (src dst : E → V) (D : E → ℝ) (hD : ∀ e, 0 ≤ D e)
    (M : ℕ) (k g : ℝ) (hk : 0 ≤ k) (hg : 0 < g) (lo hi : Finset V) (hd : Disjoint lo hi) :
    0 ≤ graphFKMean src dst D M k g lo hi true - graphFKMean src dst D M k g lo hi false := by
  apply sub_nonneg.mpr
  apply fkPinned_directionalEnergy_mono _ _ _ _ (graphPinColumns_disjoint M hd) _ _
    (graphFKCoupling_nonneg M (fun e => k*D e) g hg (fun e => mul_nonneg hk (hD e)))
  rintro (⟨e,t⟩|z)
  · exact div_nonneg (hD e) (by positivity)
  · exact le_rfl

theorem graphPinnedQuantumMean_sub_ge_columns {C : Type*} [Fintype C]
    (src dst : E → V) (D : E → ℝ) (hD : ∀ e, 0 ≤ D e) (k g : ℝ)
    (hk : 0 ≤ k) (hg : 0 < g) (lo hi : Finset V) (hd : Disjoint lo hi)
    (len : ℕ) (x : C → ℕ → V) (edge : C × Fin len ↪ E)
    (ends : ∀ c (i : Fin len), src (edge (c,i)) = x c i ∧ dst (edge (c,i)) = x c (i+1 : ℕ))
    (hlo : ∀ c, x c 0 ∈ lo) (hhi : ∀ c, x c len ∈ hi)
    (m d : ℝ) (hm : 0 < m) (hd₀ : 0 ≤ d) (he : ∀ p, d ≤ D (edge p))
    (hmag : ∀ c i, i ≤ len → m < graphPinnedQuantumMean src dst (fun e => k*D e) g lo hi true
      (fun s => spin (s (x c i)))) :
    (Fintype.card C : ℝ)*d*(2*m^2) ≤
      graphPinnedQuantumMean src dst (fun e => k*D e) g lo hi true (graphBondEnergy src dst D) -
      graphPinnedQuantumMean src dst (fun e => k*D e) g lo hi false (graphBondEnergy src dst D) := by
  let J := fun e => k*D e
  have ht : ∀ᶠ M : ℕ in atTop, ∀ c (i : Fin (len+1)),
      m < fkPinnedExpectation (graphFKSrc src) (graphFKDst dst) (graphPinColumns M lo) (graphPinColumns M hi)
        (graphFKCoupling M J g) true (fun s => spin (s (x c i,0))) := by
    apply eventually_all.mpr
    intro c
    apply eventually_all.mpr
    intro i
    exact (graphFKExpectation_tendsto_quantumMean src dst J g hg lo hi hd true
      (fun s => spin (s (x c i))) (fun _ => 0)).eventually_const_lt (hmag c i (by omega))
  apply ge_of_tendsto ((graphFKMean_tendsto src dst D k g hg lo hi hd true).sub
    (graphFKMean_tendsto src dst D k g hg lo hi hd false))
  filter_upwards [ht] with M hM
  let EC : ((C × Fin (M+1)) × Fin len) ↪ GraphFKEdge V E M := {
    toFun := fun p => .inl (edge (p.1.1,p.2),p.1.2)
    inj' := by
      rintro ⟨⟨c,t⟩,i⟩ ⟨⟨c',t'⟩,i'⟩ h
      have h' := Sum.inl.inj h
      have hc := edge.injective (congrArg Prod.fst h')
      simp only [Prod.mk.injEq] at h' hc ⊢
      aesop }
  let X (c : C × Fin (M+1)) (i : ℕ) : GraphFKVertex V M := (x c.1 i,c.2)
  have h := fkPinned_directionalEnergy_ge_columns
    (graphFKSrc src) (graphFKDst dst) (graphPinColumns M lo) (graphPinColumns M hi)
    (graphPinColumns_disjoint M hd) (graphFKCoupling M J g) (graphFKDirection M D)
    (graphFKCoupling_nonneg M J g hg (fun e => mul_nonneg hk (hD e)))
    (by rintro (⟨e,t⟩|z); exact div_nonneg (hD e) (by positivity); exact le_rfl)
    len X EC
    (fun c i => Or.inl ⟨by
      change (src (edge (c.1,i)), c.2) = (x c.1 i, c.2)
      rw [(ends c.1 i).1], by
      change (dst (edge (c.1,i)), c.2) = (x c.1 (i+1 : ℕ), c.2)
      rw [(ends c.1 i).2]⟩)
    (fun c => Finset.mem_product.mpr ⟨hlo c.1,Finset.mem_univ _⟩)
    (fun c => Finset.mem_product.mpr ⟨hhi c.1,Finset.mem_univ _⟩)
    m (d / ((M+1 : ℕ) : ℝ)) hm (div_nonneg hd₀ (by positivity))
    (fun p => div_le_div_of_nonneg_right (he (p.1.1,p.2)) (by positivity))
    (fun c i hi_len => by
      change m ≤ fkPinnedExpectation (graphFKSrc src) (graphFKDst dst) (graphPinColumns M lo)
        (graphPinColumns M hi) (graphFKCoupling M J g) true (fun s => spin (s (x c.1 i,c.2)))
      have h₁ := graphFKExpectation_eq_transfer src dst J g hg M lo hi true (fun s => spin (s (x c.1 i))) c.2
      have h₀ := graphFKExpectation_eq_transfer src dst J g hg M lo hi true (fun s => spin (s (x c.1 i))) 0
      exact (hM c.1 ⟨i,by omega⟩).le.trans_eq (h₀.trans h₁.symm))
  rw [show (Fintype.card (C × Fin (M+1)) : ℝ) * (d / ((M+1 : ℕ) : ℝ)) * (2*m^2) =
      (Fintype.card C : ℝ)*d*(2*m^2) by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    field_simp] at h
  exact h

/-- An actual quantum pressure estimate on a general spatial graph, with
one-point input in the physical matching-pin Gibbs state. The coupling
interval is handled by dominated convergence, not by interchanging a
derivative and a mesh limit. -/
theorem graphPinnedRatio_le_exp_of_columns {C : Type*} [Fintype C]
    (src dst : E → V) (D : E → ℝ) (hD : ∀ e, 0 ≤ D e) (g : ℝ)
    (hg : 0 < g) (lo hi : Finset V) (hd : Disjoint lo hi) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (len : ℕ) (x : C → ℕ → V) (edge : C × Fin len ↪ E)
    (ends : ∀ c (i : Fin len), src (edge (c,i)) = x c i ∧ dst (edge (c,i)) = x c (i+1 : ℕ))
    (hlo : ∀ c, x c 0 ∈ lo) (hhi : ∀ c, x c len ∈ hi)
    (m d : ℝ) (hm : 0 < m) (hd₀ : 0 ≤ d) (he : ∀ p, d ≤ D (edge p))
    (hmag : ∀ k ∈ Set.Icc a b, ∀ c i, i ≤ len →
      m < graphPinnedQuantumMean src dst (fun e => k*D e) g lo hi true (fun s => spin (s (x c i)))) :
    graphPinnedPartition src dst (fun e => b*D e) g lo hi false /
      graphPinnedPartition src dst (fun e => b*D e) g lo hi true ≤
        Real.exp (-(Fintype.card C : ℝ)*d*(2*m^2)*(b-a)) := by
  let c₀ := (Fintype.card C : ℝ)*d*(2*m^2)
  let P := fun (k : ℝ) v => graphPinnedPartition src dst (fun e => k*D e) g lo hi v
  let B := fun (M : ℕ) (k : ℝ) => graphFKMean src dst D M k g lo hi true -
    graphFKMean src dst D M k g lo hi false
  let q := fun k => graphPinnedQuantumMean src dst (fun e => k*D e) g lo hi true (graphBondEnergy src dst D) -
    graphPinnedQuantumMean src dst (fun e => k*D e) g lo hi false (graphBondEnergy src dst D)
  let debt := fun M k => max (0:ℝ) (c₀ - B M k)
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hP (k : ℝ) (v : Bool) : 0 < P k v := graphPinnedPartition_pos _ _ _ _ _ _ hd _
  have hcont (M : ℕ) : Continuous (B M) := (graphFKMean_continuous _ _ _ _ _ _ _ hd true).sub
    (graphFKMean_continuous _ _ _ _ _ _ _ hd false)
  have hdc (M : ℕ) : Continuous (debt M) := continuous_const.max (continuous_const.sub (hcont M))
  have hu : Set.uIoc a b ⊆ Set.Icc a b := by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self
  have hz : Tendsto (fun M : ℕ => ∫ k in a..b, debt M k) atTop (𝓝 0) := by
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := a) (b := b) (F := debt) (f := fun _ => (0 : ℝ)) (l := atTop)
      (fun _ => c₀) (Eventually.of_forall fun M => (hdc M).aestronglyMeasurable)
      (Eventually.of_forall fun M => Filter.Eventually.of_forall fun k hx => ?_)
      intervalIntegrable_const (Filter.Eventually.of_forall fun k hx => ?_)
    · simpa using h
    · rw [Real.norm_of_nonneg (le_max_left _ _ : (0:ℝ) ≤ debt M k)]
      exact max_le hc₀ (sub_le_self _ (graphFKMean_sub_nonneg src dst D hD M k g
        (ha.trans (hu hx).1) hg lo hi hd))
    · have hq : c₀ ≤ q k := graphPinnedQuantumMean_sub_ge_columns src dst D hD k g
          (ha.trans (hu hx).1) hg lo hi hd len x edge ends hlo hhi m d hm hd₀ he (hmag k (hu hx))
      have hqd : Tendsto (fun M => B M k) atTop (𝓝 (q k)) :=
        (graphFKMean_tendsto _ _ _ _ _ hg _ _ hd true).sub (graphFKMean_tendsto _ _ _ _ _ hg _ _ hd false)
      have hlim : Tendsto (fun M : ℕ => max (0:ℝ) (c₀-B M k)) atTop (𝓝 (max 0 (c₀-q k))) :=
        tendsto_const_nhds.max (tendsto_const_nhds.sub hqd)
      simpa only [max_eq_left (sub_nonpos.mpr hq)] using hlim
  have hmain := integral_graphFKMean_sub_tendsto src dst D g hg lo hi hd a b
  have hdiff : c₀*(b-a) ≤ Real.log (P b true / P b false) - Real.log (P a true / P a false) := by
    have ht : Tendsto (fun M : ℕ => (∫ k in a..b, B M k) + ∫ k in a..b, debt M k) atTop
        (𝓝 (Real.log (P b true / P b false) - Real.log (P a true / P a false))) := by
      simpa only [add_zero,Pi.add_def] using hmain.add hz
    apply ge_of_tendsto ht
    refine Eventually.of_forall fun M => ?_
    rw [← intervalIntegral.integral_add ((hcont M).intervalIntegrable _ _) ((hdc M).intervalIntegrable _ _)]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
      (f := fun _ => c₀) (g := fun k => B M k + debt M k) intervalIntegrable_const
      (((hcont M).add (hdc M)).intervalIntegrable _ _)
      (fun k _ => by dsimp only [debt]; linarith [le_max_right (0:ℝ) (c₀-B M k)])
    simpa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hmono
  have hbase : P a false / P a true ≤ 1 := by
    apply le_of_tendsto (graphFKNoPinConnection_tendsto src dst (fun e => a*D e) g hg lo hi hd)
    exact Eventually.of_forall fun M => (fkNoPinConnectionProbability_mem_Icc _ _ _ _ _
      (graphFKCoupling_nonneg M (fun e => a*D e) g hg (fun e => mul_nonneg ha (hD e)))).2
  have hlog₀ := Real.log_nonneg ((one_le_div (hP _ _)).mpr ((div_le_one (hP _ _)).mp hbase))
  rw [show -(Fintype.card C : ℝ)*d*(2*m^2)*(b-a) = -(c₀*(b-a)) by dsimp [c₀]; ring]
  change P b false / P b true ≤ Real.exp (-(c₀*(b-a)))
  rw [← Real.log_le_iff_le_exp (div_pos (hP _ _) (hP _ _)), Real.log_div (hP b false).ne' (hP b true).ne']
  rw [Real.log_div (hP b true).ne' (hP b false).ne'] at hdiff
  linarith

end TFIMCKG
