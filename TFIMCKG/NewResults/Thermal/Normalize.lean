module

public import TFIMCKG.OrderedGraphTrotter
public import TFIMCKG.NewResults.Walls.Order
import TFIMCKG.ExteriorRegisterReindex

/-!
# Thermal normalization of the finite graph mesh

Appendix I.1.1, pp. 106–107, L4514–4516. With no pinned vertices
the spatial register is the entire spin space. The transfer prefactor
is common to all couplings on a fixed vertex set, including signed ones.
-/

@[expose] public noncomputable section
namespace TFIMCKG

open Filter
open scoped Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (s d : E → V) (J : E → ℝ)

/-- With empty pins, relabeling the register gives the full thermal trace. -/
theorem graphPinnedPartition_empty (g : ℝ) (v : Bool) :
    graphPinnedPartition s d J g ∅ ∅ v = partitionFunction (graphTFIM s d J g) := by
  let e : GraphPinned (∅ : Finset V) ∅ v ≃ SpinConfig V :=
    Equiv.subtypeUnivEquiv (by simp [fkPins])
  have he : graphPinnedHamiltonian s d J g ∅ ∅ v =
      exteriorRegisterReindex e.symm (graphTFIM s d J g) := rfl
  rw [graphPinnedPartition, he, partitionFunction, partitionFunction,
    gibbsWeight, gibbsWeight, ← map_neg, ← exteriorRegisterReindex_exp,
    exteriorRegisterReindex_trace]

/-- The zero-field mesh partition is the empty-pin spin sum. -/
theorem fkPinnedSpinPartition_empty_eq_exp (v : Bool) :
    fkPinnedSpinPartition s d ∅ ∅ J v = Real.exp (fieldLogZ s d J 0) := by
  rw [fieldLogZ, Real.exp_log (disorderedSpinNormalized_den_pos _
    (disorderedIsingWeight_pos _ _ _ _))]
  have hp (z : SpinConfig V) : fkPins ∅ ∅ v z := by simp [fkPins]
  simp only [fkPinnedSpinPartition, hp, ite_true, disorderedIsingWeight, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, Real.exp_zero, mul_one]
  rw [Subsingleton.elim (fun a b : V => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq V)]

/-- Finite-volume Trotter limit with arbitrary real edge couplings. -/
theorem graphSpinPartition_tendsto (g : ℝ) (hg : 0 < g) :
    Tendsto (fun M => graphTransferConstant V M g ^ (M+1) *
      Real.exp (fieldLogZ (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) 0))
      atTop (𝓝 (partitionFunction (graphTFIM s d J g))) := by
  have h := graphPinnedSpinPartition_tendsto s d J g hg ∅ ∅ (by simp) true
  rw [graphPinnedPartition_empty] at h
  simpa only [graphPinColumns, Finset.empty_product, fkPinnedSpinPartition_empty_eq_exp] using h

/-- Log of the temporal prefactor along one full time circle. -/
def graphTransferLogPerSite (g : ℝ) (M : ℕ) :=
  ((M+1 : ℕ) : ℝ) * Real.log (trotterTemporalPrefactor (g / ((M+1 : ℕ) : ℝ)))

/-- The transfer correction to the log partition scales with spatial volume. -/
theorem graphFieldLogZ_tendsto (g : ℝ) (hg : 0 < g) :
    Tendsto (fun M => fieldLogZ (graphFKSrc s) (graphFKDst d) (graphFKCoupling M J g) 0 +
      (Fintype.card V : ℝ) * graphTransferLogPerSite g M)
      atTop (𝓝 (Real.log (partitionFunction (graphTFIM s d J g)))) := by
  have hp := partitionFunction_pos _ (graphTFIM_isHermitian s d J g)
  refine ((graphSpinPartition_tendsto s d J g hg).log hp.ne').congr fun M => ?_
  rw [Real.log_mul (pow_ne_zero _ (graphTransferConstant_pos V M g).ne') (Real.exp_ne_zero _),
    Real.log_exp, Real.log_pow, graphTransferConstant, Real.log_pow, graphTransferLogPerSite]
  ring

open scoped Matrix.Norms.Operator in
/-- Field continuity at fixed volume includes the classical point. -/
theorem graphTFIM_logPartition_continuous :
    Continuous (fun g => Real.log (partitionFunction (graphTFIM s d J g))) := by
  have hQ : Continuous (fun g => graphTFIM s d J g) := by unfold graphTFIM; fun_prop
  have hZ : Continuous (fun g => partitionFunction (graphTFIM s d J g)) :=
    Complex.continuous_re.comp (NormedSpace.exp_continuous.comp hQ.neg).matrix_trace
  exact hZ.log fun g => (partitionFunction_pos _ (graphTFIM_isHermitian s d J g)).ne'

end TFIMCKG
