module
public import TFIMCKG.Unconditional.CDL.Endpoint

/-! # The unrescaled single-pair estimate

The analytic argument follows the spectral factorization of Chen, Ding and
Lu, Appendix C, Lemma C.3 (arXiv:2610.31571). The scalar contraction and
its identification with the original differential are both proved here. -/

@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

open CDL in
/-- A single nonnegative constant works for every finite dimension, every
Hermitian Gibbs generator and all trial matrices in the stated interface. -/
theorem entropyFlowCDLSinglePairBound_exists :
    ∃ c : ℝ, 0 ≤ c ∧ EntropyFlowCDLSinglePairBound c := by
  obtain ⟨K,hK,h⟩ := contraction
  refine ⟨K,hK,?_⟩
  intro n _ _ _ Q hQ Y H C hY _ hH hC Ω D hD
  rw [pairTerm_re hY (gibbsSqrt_posDef Q hQ) hH hC hD]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [pairTerm_full hY hQ]
  refine (h (frequency hQ) (fun r : n × n => hY.eigenvalues r.1)
    (fun r => hY.eigenvalues r.2) (coeff hY hQ H) (fun r => coeff hY hQ C r.swap)).trans_eq ?_
  exact congrArg₂ (fun u v => K*u*v)
    (signal_eq hY hQ H (Equiv.refl (n × n))) (signal_eq hY hQ C (Equiv.prodComm n n))

end TFIMCKG
