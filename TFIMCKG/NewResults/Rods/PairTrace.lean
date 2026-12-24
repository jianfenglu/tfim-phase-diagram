module

public import TFIMCKG.NewResults.Rods.PairMesh

/-! The two-slice indicator on a finite periodic mesh as a normalized transfer trace. -/

@[expose] public noncomputable section
namespace TFIMCKG

/-- Diagonal projector onto the spatial configuration `x`. -/
def pairPin {L : ℕ} (x : SpinConfig (Site L)) :
    Matrix (SpinConfig (Site L)) (SpinConfig (Site L)) ℂ :=
  Matrix.diagonal (fun z => if z = x then (1 : ℂ) else 0)

private theorem pairMesh_weight_eq (L M : ℕ) (b : Boundary) (K g : ℝ)
    (s : FKTrotterVertex L M → Bool) :
    disorderedIsingWeight (graphFKSrc (spinSpatialSrc (L := L) (b := b)))
      (graphFKDst spinSpatialDst) (graphFKCoupling M (fun _ => K) g) (fun _ => 0) s =
      fkTrotterSpinWeight L M b K g s := by
  unfold disorderedIsingWeight fkTrotterSpinWeight fkSpinWeight
  simp only [zero_mul, Finset.sum_const_zero, Real.exp_zero, mul_one]
  apply Finset.prod_congr rfl
  intro e _
  cases e <;> rfl

private theorem pairPin_trace_eq_sum (L M : ℕ) (b : Boundary) (K : ℝ) {g : ℝ}
    (hg : 0 < g) (k : Fin (M+1)) (y x : SpinConfig (Site L)) :
    let T := tfimTrotterTransfer L M b K g
    (T ^ k.val * pairPin y * T ^ (M+1-k.val) * pairPin x).trace.re =
      tfimTrotterLinkConstant L M g ^ (M+1) *
        ∑ s : FKTrotterVertex L M → Bool, fkTrotterSpinWeight L M b K g s *
          (if (fun i => s (i,k)) = y ∧ (fun i => s (i,0)) = x then 1 else 0) := by
  intro T
  unfold pairPin
  rw [matrixCyclic_marked_trace T _ _ M k, Complex.re_sum, Finset.mul_sum]
  apply Fintype.sum_equiv (fkTrotterTrajectoryEquiv L M)
  intro w
  dsimp only [T]
  rw [tfimTrotterTraceProduct_eq_spinWeight L M b K g hg]
  dsimp only [fkTrotterSpinWeight, fkTrotterTrajectoryEquiv, Equiv.coe_fn_mk]
  by_cases hy : w k = y <;> by_cases hx : w 0 = x <;>
    simp only [hy, hx, and_self, false_and, and_false, ↓reduceIte,
      zero_mul, mul_zero, one_mul, mul_one, Complex.zero_re, Complex.ofReal_re]

/-- The time-zero slice is pinned to `x` and the halfway slice to `y`.
Both arcs have exactly `n+1` steps, including on the two-slot mesh. -/
theorem pairMeshMean_eq_trace (L : ℕ) (b : Boundary) (K : ℝ) {g : ℝ}
    (hg : 0 < g) (n : ℕ) (y x : SpinConfig (Site L)) :
    let T := tfimTrotterTransfer L (2*n+1) b K g
    pairMeshMean L b K g n (fun u v => if u = y ∧ v = x then 1 else 0) =
      (T ^ (n+1) * pairPin y * T ^ (n+1) * pairPin x).trace.re /
        (tfimTrotterFiniteWeight L (2*n+1) b K g).trace.re := by
  have ht := pairPin_trace_eq_sum L (2*n+1) b K hg (pairMeshSlot n) y x
  dsimp only at ht ⊢
  rw [show (pairMeshSlot n).val = n+1 from rfl,
    show 2*n+1+1-(n+1) = n+1 by omega] at ht
  have hc : tfimTrotterLinkConstant L (2*n+1) g ^ (2*n+1+1) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (trotterTemporalPrefactor_pos _).ne')
  rw [ht, tfimTrotterFiniteWeight_trace_eq_spinPartition L (2*n+1) b K g hg,
    mul_div_mul_left _ _ hc]
  unfold pairMeshMean disorderedIsingMean disorderedLawMean disorderedSpinNormalized
    fkTrotterSpinPartition
  simp_rw [pairMesh_weight_eq, div_mul_eq_mul_div, ← Finset.sum_div]

end TFIMCKG
