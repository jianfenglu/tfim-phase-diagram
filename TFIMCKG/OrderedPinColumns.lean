module

public import TFIMCKG.OrderedPinGinibre

/-! From finite Ginibre inequalities to the pinned pressure comparison. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Topology BigOperators Classical

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The actual directional mean is linear in the weights of the physical
bond observables, for both choices of pins. -/
theorem fkPinnedExpectation_directionalEnergy (src dst : E → V) (lo hi : Finset V)
    (J D : E → ℝ) (v : Bool) :
    fkPinnedExpectation src dst lo hi J v (fkDirectionalEnergy src dst D) =
      ∑ e, D e * fkPinnedExpectation src dst lo hi J v
        (fun s => spin (s (src e)) * spin (s (dst e))) := by
  classical
  unfold fkPinnedExpectation fkDirectionalEnergy
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : fkPins lo hi v s
  · simp only [ite_eq_left hs, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun e _ => by ring)
  · simp [hs]

/-- At ferromagnetic couplings the *entire* plus/mixed difference of the
directional energy is nonnegative when all edge directions are nonnegative. -/
theorem fkPinned_directionalEnergy_mono (src dst : E → V) (lo hi : Finset V)
    (hd : Disjoint lo hi) (J D : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hD : ∀ e, 0 ≤ D e) :
    fkPinnedExpectation src dst lo hi J false (fkDirectionalEnergy src dst D) ≤
      fkPinnedExpectation src dst lo hi J true (fkDirectionalEnergy src dst D) := by
  rw [fkPinnedExpectation_directionalEnergy, fkPinnedExpectation_directionalEnergy]
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (hD e)
  have h := fkPinned_ginibre_bond src dst lo hi hd J hJ (src e) (dst e)
  dsimp only at h
  linarith [(abs_nonneg _).trans h]

private theorem pinColsDisjoint {L : ℕ} (M : ℕ) {lo hi : Finset (Site L)} (hd : Disjoint lo hi) :
    Disjoint (fkPinColumns M lo) (fkPinColumns M hi) := by
  classical
  apply Finset.disjoint_left.mpr
  rintro ⟨x,t⟩ hx hy
  exact Finset.disjoint_left.mp hd (show x ∈ lo by simpa [fkPinColumns] using hx)
    (by simpa [fkPinColumns] using hy)

/-- Monotonicity of the pinned quantum log ratio in the ferromagnetic
coupling K at fixed positive transverse field. This is a physical
finite-volume statement; it does not presume a bound on magnetization. -/
theorem tfimPinnedLogRatio_monotone (L : ℕ) (b : Boundary) (g : ℝ) (hg : 0 < g)
    (lo hi : Finset (Site L)) (hd : Disjoint lo hi) {k₀ k₁ : ℝ} (hk₀ : 0 ≤ k₀)
    (hk : k₀ ≤ k₁) :
    Real.log (tfimPinnedPartition L b k₀ g lo hi true / tfimPinnedPartition L b k₀ g lo hi false) ≤
      Real.log (tfimPinnedPartition L b k₁ g lo hi true / tfimPinnedPartition L b k₁ g lo hi false) := by
  apply sub_nonneg.mp
  apply ge_of_tendsto (integral_fkPinMeshMean_sub_tendsto_quantumLogRatio L b g hg lo hi hd k₀ k₁)
  apply Eventually.of_forall
  intro M
  apply intervalIntegral.integral_nonneg hk
  intro k hk'
  unfold fkPinMeshMean
  simp_rw [← fkDirectionalEnergy_spatial_eq_sliceAverage]
  apply sub_nonneg.mpr
  apply fkPinned_directionalEnergy_mono _ _ _ _ (pinColsDisjoint M hd)
    _ _ (fkTrotterCoupling_nonneg (hk₀.trans hk'.1) hg)
  rintro (i|i) <;> simp [fkTrotterSpatialDirection]; positivity

/-- A family of edge-disjoint columns yields a transverse-area lower bound
on the true directional derivative. The columns may share vertices,
but no physical edge is charged twice; the orientation of an edge is immaterial.
The unused bonds contribute nonnegatively by Ginibre. -/
theorem fkPinned_directionalEnergy_ge_columns {C : Type*} [Fintype C]
    (src dst : E → V) (lo hi : Finset V) (hd : Disjoint lo hi) (J D : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hD : ∀ e, 0 ≤ D e) (n : ℕ) (x : C → ℕ → V)
    (edge : C × Fin n ↪ E)
    (ends : ∀ c (k : Fin n),
      (src (edge (c,k)) = x c k ∧ dst (edge (c,k)) = x c (k+1 : ℕ)) ∨
      (dst (edge (c,k)) = x c k ∧ src (edge (c,k)) = x c (k+1 : ℕ)))
    (hlo : ∀ c, x c 0 ∈ lo) (hhi : ∀ c, x c n ∈ hi)
    (m d : ℝ) (hm : 0 < m) (hd₀ : 0 ≤ d) (hedge : ∀ ck, d ≤ D (edge ck))
    (hmag : ∀ c k, k ≤ n → m ≤ fkPinnedExpectation src dst lo hi J true
      (fun s => spin (s (x c k)))) :
    (Fintype.card C : ℝ)*d*(2*m^2) ≤
      fkPinnedExpectation src dst lo hi J true (fkDirectionalEnergy src dst D) -
      fkPinnedExpectation src dst lo hi J false (fkDirectionalEnergy src dst D) := by
  classical
  let mean := fkPinnedExpectation src dst lo hi J
  let Δ := fun i j : V => mean true (fun s => spin (s i)*spin (s j)) -
    mean false (fun s => spin (s i)*spin (s j))
  have hnon (i j : V) : 0 ≤ Δ i j :=
    (abs_nonneg _).trans (fkPinned_ginibre_bond src dst lo hi hd J hJ i j)
  have hsym (i j : V) : Δ i j = Δ j i := by
    dsimp only [Δ]
    have heq : (fun s : V → Bool => spin (s i)*spin (s j)) =
        fun s => spin (s j)*spin (s i) := funext fun _ => mul_comm _ _
    rw [heq]
  have horient (c : C) (k : Fin n) :
      Δ (x c k) (x c (k+1 : ℕ)) = Δ (src (edge (c,k))) (dst (edge (c,k))) := by
    rcases ends c k with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂,hsym]
  have hcol (c : C) : 2*m^2 ≤ ∑ k : Fin n, Δ (x c k) (x c (k+1 : ℕ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => Δ (x c k) (x c (k+1)))]
    exact fkPinned_ginibre_column src dst lo hi hd J hJ (x c) n (hlo c) (hhi c) m hm (hmag c)
  calc
    _ = ∑ _c : C, d*(2*m^2) := by simp [mul_assoc]
    _ ≤ ∑ c : C, d * ∑ k : Fin n, Δ (x c k) (x c (k+1 : ℕ)) :=
      Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (hcol c) hd₀)
    _ = ∑ ck : C × Fin n, d * Δ (x ck.1 ck.2) (x ck.1 (ck.2+1 : ℕ)) := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
    _ ≤ ∑ e, D e * Δ (src e) (dst e) := by
      apply Finset.sum_le_sum_of_injOn edge edge.injective.injOn (Finset.subset_univ _)
      · rintro ⟨c,k⟩ _
        rw [horient]
        exact mul_le_mul_of_nonneg_right (hedge _) (hnon _ _)
      · intro e _ _
        exact mul_nonneg (hD e) (hnon _ _)
    _ = _ := by
      rw [fkPinnedExpectation_directionalEnergy, fkPinnedExpectation_directionalEnergy,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      exact mul_sub _ _ _

end TFIMCKG
