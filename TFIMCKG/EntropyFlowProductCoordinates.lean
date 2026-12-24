module
public import TFIMCKG.EntropyFlowPolynomialReverseFrame
public import TFIMCKG.ExteriorTiltedWeylTensor
import all TFIMCKG.ProductPairedQubits
import all TFIMCKG.RegionalPauliTwirl

/-! The maximally mixed start uses the same normalized product Weyl frame
as the physical number comparison, and preserves the spatial tensor algebra
in both directions. The finite relabeling of the excitation register is
onsite; no Pauli identity on the physical register is assumed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker

def entropyFlowProductFrame (L : ℕ) : TFIMExcitationFrame L :=
  (exteriorTiltProductONB (Site L)).repr.symm

/-- Converse of the checked paired-to-excitation tensor readout, with the
same inside/outside relabeling. -/
theorem entropyFlow_excitation_tensor_mem {L : ℕ} (S : Finset (Site L))
    (C : Matrix (ExcConfig (Site L)) (ExcConfig (Site L)) ℂ)
    (M : Matrix (ExcConfig S) (ExcConfig S) ℂ)
    (hC : C.submatrix (excitationSplit S).symm (excitationSplit S).symm =
      M⊗ₖ(1:Matrix (ExcConfig (SpinOutside S)) _ ℂ)) :
    regionalMatrixReindex (excitationQubitRegister (Site L)) C∈
      spinCutAlgebra (excitationPairedSet S:Set (Site L×Bool)) := by
  let B := M.submatrix (eIn S).symm (eIn S).symm
  let Z := excitationQubitRegister (Site L)
  let E := excitationSplit S
  let F := spinRegisterSplit (excitationPairedSet S)
  have hSplit (z : ExcConfig (Site L)) : F (Z z) = (eIn S (E z).1,eOut S (E z).2) := rfl
  have he : regionalMatrixReindex Z C=spinEmbedInterior (excitationPairedSet S) B := by
    ext a b
    let u := Z.symm a
    let v := Z.symm b
    have hA : Z u=a := Z.apply_symm_apply a
    have hB : Z v=b := Z.apply_symm_apply b
    rw [←hA,←hB,spinEmbedInterior_entries,hSplit,hSplit]
    have hf := congrFun (congrFun hC (E u)) (E v)
    change C (E.symm (E u)) (E.symm (E v)) =
      (M⊗ₖ(1:Matrix (ExcConfig (SpinOutside S)) _ ℂ)) (E u) (E v) at hf
    rw [E.symm_apply_apply,E.symm_apply_apply] at hf
    change C (Z.symm (Z u)) (Z.symm (Z v))=
      (B⊗ₖ(1:SpinCutMatrix (SpinOutside (excitationPairedSet S))))
        (eIn S (E u).1,eOut S (E u).2) (eIn S (E v).1,eOut S (E v).2)
    rw [Z.symm_apply_apply,Z.symm_apply_apply,hf]
    simp only [B,Matrix.submatrix_apply,Equiv.symm_apply_apply,
      Matrix.one_apply,Equiv.apply_eq_iff_eq,Matrix.kroneckerMap_apply]
  rw [he]
  exact spinEmbedInterior_mem _ _

private theorem entropyFlow_excitation_apply_to_clm {L : ℕ} (W : TFIMExcitationFrame L)
    (A : ExteriorLROp (Site L)) :
    excitationTransportOnPaired W ((exteriorLRPairedMap (Site L)).symm A) =
      regionalMatrixReindex (excitationQubitRegister (Site L))
        ((Matrix.toEuclideanCLM (𝕜:=ℂ)).symm
          (W.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv A)) := by
  change regionalMatrixReindex (excitationQubitRegister (Site L))
    ((Matrix.toEuclideanCLM (𝕜:=ℂ)).symm
      (W.symm.conjStarAlgEquiv ((exteriorLRPairedMap (Site L))
        ((exteriorLRPairedMap (Site L)).symm A)))) = _
  rw [StarAlgEquiv.apply_symm_apply]
  rfl

theorem entropyFlowProductFrame_preserves_paired {L : ℕ} (S : Finset (Site L))
    (C : SpinCutMatrix (Site L×Bool))
    (hC : C∈spinCutAlgebra (excitationPairedSet S:Set (Site L×Bool))) :
    excitationTransportOnPaired (entropyFlowProductFrame L) C∈
      spinCutAlgebra (excitationPairedSet S:Set (Site L×Bool)) := by
  let W := entropyFlowProductFrame L
  let A := exteriorLRPairedMap (Site L) C
  let e := exteriorLRPairedMap (Site L)
  have hA : exteriorDoubledLocalCLM (S:Set (Site L)) A :=
    exterior_lr_paired_supported_to_clm S hC
  obtain ⟨M,hM⟩ := exterior_tilt_weyl_product_support S A hA
  have hC' : C=e.symm A := (e.symm_apply_apply C).symm
  rw [hC',entropyFlow_excitation_apply_to_clm]
  exact entropyFlow_excitation_tensor_mem S _ M hM

private theorem entropyFlow_mem_of_paired_exterior_centralizer {s : Type*} [Fintype s] [DecidableEq s]
    (S : Finset s) (A : SpinCutMatrix s)
    (hA : ∀ B∈spinCutAlgebra ((S:Set s)ᶜ),Commute A B) :
    A∈spinCutAlgebra (S:Set s) := by
  let E := regionalMatrixReindex (spinRegisterSplit S)
  have hh (u : ↥(unitary (SpinCutMatrix (SpinOutside S)))) :
      Commute (E A) (1⊗ₖ(u:SpinCutMatrix (SpinOutside S))) := by
    let B := spinEmbedExterior S (u:SpinCutMatrix (SpinOutside S))
    have h := (hA B (spinEmbedExterior_mem S _)).map E
    have hB : B = E.symm (1⊗ₖ(u:SpinCutMatrix (SpinOutside S))) := rfl
    rw [hB,E.apply_symm_apply] at h
    exact h
  obtain ⟨M,hM⟩ := regional_eq_tensor_one_of_commute_exterior (E A) hh
  have he : A=spinEmbedInterior S M := by
    change A=E.symm (M⊗ₖ(1:SpinCutMatrix (SpinOutside S)))
    rw [←hM,E.symm_apply_apply]
  rw [he]
  exact spinEmbedInterior_mem _ _

theorem entropyFlowProductFrame_inverse_preserves_paired {L : ℕ} (S : Finset (Site L))
    (B : SpinCutMatrix (Site L×Bool))
    (hB : B∈spinCutAlgebra (excitationPairedSet S:Set (Site L×Bool))) :
    (excitationTransportOnPaired (entropyFlowProductFrame L)).symm B∈
      spinCutAlgebra (excitationPairedSet S:Set (Site L×Bool)) := by
  let T := excitationTransportOnPaired (entropyFlowProductFrame L)
  apply entropyFlow_mem_of_paired_exterior_centralizer
  intro C hC
  have he : excitationPairedSet Sᶜ=(excitationPairedSet S)ᶜ := by
    ext z; simp [excitationPairedSet]
  rw [←Finset.coe_compl,←he] at hC
  have hTC := entropyFlowProductFrame_preserves_paired Sᶜ C hC
  rw [he,Finset.coe_compl] at hTC
  have hComm : Commute B (T C) := commute_of_spinCutAlgebra_disjoint disjoint_compl_right hB hTC
  have h := hComm.map T.symm
  simpa only [T.symm_apply_apply] using h

theorem entropyFlowProductFrame_vacuum (L : ℕ) (b : Boundary) :
    entropyFlowProductFrame L (WithLp.toLp 2 (Pi.single (0:ExcConfig (Site L)) (1:ℂ))) =
      gaussianVectorizeEquiv _ (gibbsSqrt (hamiltonian L b 0 0) (hamiltonian_isHermitian L b 0 0)) := by
  let B := exteriorTiltProductONB (Site L)
  change B.repr.symm (EuclideanSpace.single (0:ExcConfig (Site L)) 1)=_
  rw [B.repr_symm_single]
  have h : hamiltonian L b 0 0=(0:SpinCutMatrix (Site L)) := by
    rw [hamiltonian_eq_spinCut_sum]
    simp [cutBondTerm,cutFieldTerm]
  simpa only [h,gibbsSqrt] using exterior_tilt_weyl_zero_gibbs L

end TFIMCKG
