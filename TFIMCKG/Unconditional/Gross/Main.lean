module
public import TFIMCKG.Unconditional.Gross.Product
public import TFIMCKG.EntropyFlowProductAnchorIntegration

/-! Discharge of the unscaled qubit Gross input to the entropy transport
argument. The bound holds for both boundary conditions and every size. -/

public section
namespace TFIMCKG

/-- A uniform product Gross constant for the existing physical Weyl frame. -/
theorem qubitProductGross : ∃ C : ℝ, 0 ≤ C ∧ EntropyFlowProductGrossBound C := by
  refine ⟨4 * Real.log 3, mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)), ?_⟩
  intro L b Y hY hn
  have hQ : hamiltonian L b 0 0 = 0 := by simp [hamiltonian]
  simpa only [hQ, gibbsSqrt, excitationTransportedNumber, entropyFlowProductFrame,
    LinearIsometryEquiv.symm_symm] using Gross.product_entropy Y hY hn

end TFIMCKG
