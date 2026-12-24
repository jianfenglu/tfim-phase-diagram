module
public import TFIMCKG.EntropyFlowPolynomialLRBoth
public import TFIMCKG.EntropyFlowResidualContinuity

/-! Replace arbitrary supported witnesses by a single continuous,
skew-preserving and contractive true paired spatial projection. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator Kronecker
variable {n g : Type*} [Fintype n] [DecidableEq n]

private theorem entropyFlow_pauli_twirl_norm (u : g→Matrix n n ℂ) (A : Matrix n n ℂ)
    (l : List g) (hu : ∀ k,‖u k‖≤1) :
    ‖exteriorLRPauliTwirl u A l‖≤‖A‖ := by
  induction l with
  | nil => exact le_rfl
  | cons k l ih =>
    let B := exteriorLRPauliTwirl u A l
    have hB : ‖u k*B*u k‖≤‖B‖ := by
      apply (norm_mul_le _ _).trans
      calc
        _ ≤ (‖u k‖*‖B‖)*‖u k‖ := mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _)
        _ ≤ (1*‖B‖)*1 := by gcongr <;> exact hu k
        _ = _ := by ring
    change ‖(1/2:ℂ) • (B+u k*B*u k)‖≤_
    rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    exact ((mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl hB))
      (by norm_num)).trans_eq (by ring)).trans ih

def entropyFlow_pauli_twirl_linear (u : g→Matrix n n ℂ)
    (l : List g) : Matrix n n ℂ→ₗ[ℂ]Matrix n n ℂ :=
  match l with
  | []=>LinearMap.id
  | k::l=>
    let P := entropyFlow_pauli_twirl_linear u l
    (1/2:ℂ) • (P + ((LinearMap.mulRight ℂ (u k)).comp (LinearMap.mulLeft ℂ (u k))).comp P)

private theorem entropyFlow_pauli_twirl_linear_apply (u : g→Matrix n n ℂ)
    (l : List g) (A : Matrix n n ℂ) :
    entropyFlow_pauli_twirl_linear u l A=exteriorLRPauliTwirl u A l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    change (1/2:ℂ) • (entropyFlow_pauli_twirl_linear u l A+
      u k*entropyFlow_pauli_twirl_linear u l A*u k)=_
    rw [ih]
    rfl

omit [DecidableEq n] in
private theorem entropyFlow_pauli_twirl_adjoint (u : g→Matrix n n ℂ) (l : List g)
    (A : Matrix n n ℂ) (hu : ∀ k,(u k).IsHermitian) :
    (exteriorLRPauliTwirl u A l)ᴴ=exteriorLRPauliTwirl u Aᴴ l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    have hh : star (1/2:ℂ)=1/2 := by simp [div_eq_mul_inv]
    simp only [exteriorLRPauliTwirl,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul,(hu k).eq,ih,hh,mul_assoc]

section Paired
variable {s : Type*} [Fintype s] [DecidableEq s]

private theorem entropyFlowPairedOutside_hermitian (S : Finset s)
    (a : SpinOutside (excitationPairedSet S)×Bool) :
    (exteriorLRPairedOutsideGenerators S a).IsHermitian := by
  rcases a with ⟨x,k⟩
  cases k
  · exact pauliX_conjTranspose _
  · exact pauliZ_conjTranspose _

private theorem entropyFlowPairedOutside_square (S : Finset s)
    (a : SpinOutside (excitationPairedSet S)×Bool) :
    exteriorLRPairedOutsideGenerators S a*exteriorLRPairedOutsideGenerators S a=1 := by
  rcases a with ⟨x,k⟩
  cases k
  · exact (pow_two (pauliX x.1)).symm.trans (pauliX_sq x.1)
  · exact pauliZ_mul_self _

private theorem entropyFlowPairedOutside_unitary (S : Finset s)
    (a : SpinOutside (excitationPairedSet S)×Bool) :
    exteriorLRPairedOutsideGenerators S a∈unitary (SpinCutMatrix (s×Bool)) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (exteriorLRPairedOutsideGenerators S a)ᴴ*exteriorLRPairedOutsideGenerators S a=1
  rw [show (exteriorLRPairedOutsideGenerators S a)ᴴ=exteriorLRPairedOutsideGenerators S a
      from (entropyFlowPairedOutside_hermitian S a).eq]
  exact entropyFlowPairedOutside_square S a

def entropyFlowPairedCutLinear (S : Finset s) : ExteriorLROp s→ₗ[ℂ]ExteriorLROp s :=
  let e := exteriorLRPairedMap s
  e.toAlgEquiv.toLinearMap.comp
    ((entropyFlow_pauli_twirl_linear (exteriorLRPairedOutsideGenerators S)
      (exteriorLRPairedOutsideWordList S)).comp e.symm.toAlgEquiv.toLinearMap)

theorem entropyFlowPairedCutLinear_apply (S : Finset s) (A : ExteriorLROp s) :
    entropyFlowPairedCutLinear S A=exteriorLRPairedTwirl S A := by
  change exteriorLRPairedMap s
    (entropyFlow_pauli_twirl_linear (exteriorLRPairedOutsideGenerators S)
      (exteriorLRPairedOutsideWordList S) ((exteriorLRPairedMap s).symm A))=_
  rw [entropyFlow_pauli_twirl_linear_apply]
  rfl

theorem entropyFlowPairedCutLinear_continuous (S : Finset s) :
    Continuous (entropyFlowPairedCutLinear S) :=
  (entropyFlowPairedCutLinear S).continuous_of_finiteDimensional

theorem entropyFlowPairedCutLinear_contract (S : Finset s) (A : ExteriorLROp s) :
    ‖entropyFlowPairedCutLinear S A‖≤‖A‖ := by
  rw [entropyFlowPairedCutLinear_apply]
  let e := exteriorLRPairedMap s
  let B := e.symm A
  change ‖e (exteriorLRPauliTwirl (exteriorLRPairedOutsideGenerators S) B
    (exteriorLRPairedOutsideWordList S))‖≤‖A‖
  rw [exterior_lr_pairedMap_norm,←e.apply_symm_apply A,exterior_lr_pairedMap_norm]
  apply entropyFlow_pauli_twirl_norm
  intro j
  let u : ↥(unitary (SpinCutMatrix (s×Bool))) :=
    ⟨_,entropyFlowPairedOutside_unitary S j⟩
  exact (CStarRing.norm_coe_unitary u).le

theorem entropyFlowPairedCutLinear_star (S : Finset s) (A : ExteriorLROp s) :
    star (entropyFlowPairedCutLinear S A)=entropyFlowPairedCutLinear S (star A) := by
  rw [entropyFlowPairedCutLinear_apply,entropyFlowPairedCutLinear_apply]
  let e := exteriorLRPairedMap s
  let u := exteriorLRPairedOutsideGenerators S
  let l := exteriorLRPairedOutsideWordList S
  change star (e (exteriorLRPauliTwirl u (e.symm A) l)) =
    e (exteriorLRPauliTwirl u (e.symm (star A)) l)
  rw [←map_star]
  apply congrArg e
  change (exteriorLRPauliTwirl u (e.symm A) l)ᴴ = _
  rw [entropyFlow_pauli_twirl_adjoint _ _ _ (entropyFlowPairedOutside_hermitian S)]
  simp only [map_star,Matrix.star_eq_conjTranspose]
  rfl

theorem entropyFlowPairedCutLinear_fixes (S : Finset s) (A : ExteriorLROp s)
    (hA : exteriorDoubledLocalCLM (S:Set s) A) :
    entropyFlowPairedCutLinear S A=A := by
  apply norm_sub_eq_zero_iff.mp
  have h (B : ExteriorLROp s) (hB : exteriorDoubledLocalCLM ((S:Set s)ᶜ) B)
      (_ : ‖B‖≤1) : ‖A*B-B*A‖≤(0:ℝ) := by
    rw [(exterior_lr_doubled_local_disjoint_commute disjoint_compl_right hA hB).eq,sub_self,norm_zero]
  have he := exterior_lr_paired_twirl_error S A 0 h
  rw [entropyFlowPairedCutLinear_apply,norm_sub_rev]
  exact le_antisymm he (norm_nonneg _)

theorem entropyFlowPairedCutLinear_error (S : Finset s) (A B : ExteriorLROp s)
    (hB : exteriorDoubledLocalCLM (S:Set s) B) :
    ‖A-entropyFlowPairedCutLinear S A‖≤2*‖A-B‖ := by
  let P := entropyFlowPairedCutLinear S
  have hp : P B=B := entropyFlowPairedCutLinear_fixes S B hB
  have h := norm_sub_le_norm_sub_add_norm_sub A B (P A)
  have he : ‖B-P A‖=‖P (B-A)‖ := by rw [map_sub,hp]
  rw [he] at h
  exact h.trans ((add_le_add le_rfl (entropyFlowPairedCutLinear_contract S (B-A))).trans_eq
    (by rw [norm_sub_rev B A,two_mul]))

end Paired
end TFIMCKG
