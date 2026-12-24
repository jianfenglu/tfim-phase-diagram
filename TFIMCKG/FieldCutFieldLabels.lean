module
public import TFIMCKG.FieldCutWeightComparison
/-! Dummy zero-strength ghost labels do not change the actual normalized
quantum mean. Reindexing the longitudinal fields also leaves it unchanged. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped BigOperators Classical Topology

theorem ghostTrotter_logWeight_split {V E H : Type*} [Fintype V] [Fintype E] [Fintype H]
    (M : ℕ) (s d : E → V) (h : H → V) (J : E → ℝ) (B : H → ℝ)
    (g : ℝ) (a : GhostTrotterVertex V M → Bool) :
    fieldCutLogWeight (ghostTrotterSrc s h) (ghostTrotterDst d) (ghostTrotterStrength M J g B) a =
      (∑ e : GraphFKEdge V E M, graphFKCoupling M J g e *
        spin (a (.inl (graphFKSrc s e))) * spin (a (.inl (graphFKDst d e)))) +
      ∑ x : H, ∑ t : Fin (M+1), (B x / ((M:ℝ)+1)) * spin (a (.inl (h x,t))) * spin (a (.inr ())) := by
  unfold fieldCutLogWeight
  rw [Fintype.sum_sum_type]
  simp only [ghostTrotterSrc, ghostTrotterDst, ghostTrotterStrength]
  exact congrArg (_ + ·) (Fintype.sum_prod_type _)

theorem ghostPinnedQuantumMean_relabelFields {V E H H' : Type*}
    [Fintype V] [Fintype E] [Fintype H] [Fintype H']
    (e : H ≃ H') (s d : E → V) (h : H' → V) (J : E → ℝ) (B : H' → ℝ)
    (g : ℝ) (hg : 0 < g) (z : V) :
    ghostPinnedQuantumMean s d (h ∘ e) J (B ∘ e) g z = ghostPinnedQuantumMean s d h J B g z := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (ghost_trotterMean_tendsto_pinnedQuantum s d (h ∘ e) J (B ∘ e) g hg z)
    (ghost_trotterMean_tendsto_pinnedQuantum s d h J B g hg z)
  filter_upwards with M
  change ghostTrotterMean M s d (h ∘ e) J (B ∘ e) g z 0 = ghostTrotterMean M s d h J B g z 0
  rw [ghostTrotterMean_weight_formula, ghostTrotterMean_weight_formula]
  apply congrArg (fun W => fieldCutWeightedMean W _)
  funext a
  rw [ghostTrotter_logWeight_split, ghostTrotter_logWeight_split]
  exact congrArg (fun b => Real.exp (_ + b)) (e.sum_comp (fun x => ∑ t : Fin (M+1),
    (B x / ((M:ℝ)+1)) * spin (a (.inl (h x,t))) * spin (a (.inr ()))))

theorem ghostPinnedQuantumMean_zeroLeft {V E H T : Type*}
    [Fintype V] [Fintype E] [Fintype H] [Fintype T]
    (s d : E → V) (h : H → V) (q : T → V) (J : E → ℝ) (B : H → ℝ)
    (g : ℝ) (hg : 0 < g) (z : V) :
    ghostPinnedQuantumMean s d (Sum.elim q h) J (Sum.elim (fun _ : T => 0) B) g z =
      ghostPinnedQuantumMean s d h J B g z := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (ghost_trotterMean_tendsto_pinnedQuantum s d (Sum.elim q h) J (Sum.elim (fun _ : T => 0) B) g hg z)
    (ghost_trotterMean_tendsto_pinnedQuantum s d h J B g hg z)
  filter_upwards with M
  change ghostTrotterMean M s d (Sum.elim q h) J (Sum.elim (fun _ : T => 0) B) g z 0 =
    ghostTrotterMean M s d h J B g z 0
  rw [ghostTrotterMean_weight_formula, ghostTrotterMean_weight_formula]
  apply congrArg (fun W => fieldCutWeightedMean W _)
  funext a
  rw [ghostTrotter_logWeight_split, ghostTrotter_logWeight_split, Fintype.sum_sum_type]
  simp

end TFIMCKG
