module
public import TFIMCKG.EntropyFlowProductCoordinates
import all TFIMCKG.RegionalPauliTwirl

/-! The physical tests at the maximally mixed start are the actual
normalized Weyl-coordinate Pauli tests. Conjugating by V supplies the
matching reverse frame, without substituting the U flow. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

def entropyFlowUnitaryIsometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] (A : E→L[ℂ]E)
    (h : star A*A=1 ∧ A*star A=1) : E≃ₗᵢ[ℂ]E where
  toLinearEquiv :=
    { A.toLinearMap with
      invFun := fun x => (star A : E→L[ℂ]E) x
      left_inv := fun x=>congrArg (fun F : E→L[ℂ]E=>F x) h.1
      right_inv := fun x=>congrArg (fun F : E→L[ℂ]E=>F x) h.2 }
  norm_map' x := by
    let U : ↥(unitary (E→L[ℂ]E)) := ⟨A,Unitary.mem_iff.mpr h⟩
    have hA : ‖A‖=1 := CStarRing.norm_coe_unitary U
    have hS : ‖star A‖=1 := (norm_star A).trans hA
    have hp := A.le_opNorm x
    have hm := (star A).le_opNorm (A x)
    have hx : (star A) (A x)=x := congrArg (fun F : E→L[ℂ]E=>F x) h.1
    rw [hA,one_mul] at hp
    rw [hx,hS,one_mul] at hm
    exact le_antisymm hp hm

private theorem entropyFlow_excitation_inverse_clm {L : ℕ} (W : TFIMExcitationFrame L)
    (B : SpinCutMatrix (Site L×Bool)) :
    exteriorLRPairedMap (Site L) ((excitationTransportOnPaired W).symm B)=
      W.conjStarAlgEquiv (Matrix.toEuclideanCLM (𝕜:=ℂ)
        ((regionalMatrixReindex (excitationQubitRegister (Site L))).symm B)) := by
  unfold excitationTransportOnPaired exteriorLRPairedMap excitationUnitaryStarEquiv
  simp only [StarAlgEquiv.symm_trans_apply,StarAlgEquiv.trans_apply,StarAlgEquiv.apply_symm_apply]
  rfl

theorem entropyFlowProductTester_local {L : ℕ} (y : Site L) (k q : Bool) :
    let B := regionalXZ (y,k) q
    let n := exteriorLRPairedMap (Site L)
      ((excitationTransportOnPaired (entropyFlowProductFrame L)).symm B)
    exteriorDoubledLocalCLM ({y}:Set (Site L)) n ∧ ‖n‖≤1 := by
  intro B n
  let S : Finset (Site L) := {y}
  have hy : (y,k)∈excitationPairedSet S := Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_univ _⟩
  have hB : B∈spinCutAlgebra (excitationPairedSet S:Set (Site L×Bool)) := by
    cases q
    · exact pauliX_mem_spinCutAlgebra hy
    · exact pauliZ_mem_spinCutAlgebra hy
  have hLoc := exterior_lr_paired_supported_to_clm S
    (entropyFlowProductFrame_inverse_preserves_paired S B hB)
  refine ⟨by simpa only [S,Finset.coe_singleton] using hLoc,?_⟩
  have hBnorm : ‖B‖≤1 := by
    cases q
    · exact (norm_pauliX_spectral (y,k)).le
    · exact (norm_pauliZ_spectral (y,k)).le
  change ‖exteriorLRPairedMap (Site L)
    ((excitationTransportOnPaired (entropyFlowProductFrame L)).symm B)‖≤1
  rw [exterior_lr_pairedMap_norm]
  exact (NonUnitalStarAlgHom.norm_apply_le _ _).trans hBnorm

theorem entropyFlowProductTester_transport {L : ℕ} (V : ExteriorLROp (Site L))
    (h : star V*V=1 ∧ V*star V=1) :
    let W₀ := entropyFlowProductFrame L
    let W := W₀.trans (entropyFlowUnitaryIsometry V h)
    ∀ y k q, ∃ n : ExteriorLROp (Site L),
      exteriorDoubledLocalCLM ({y}:Set (Site L)) n ∧ ‖n‖≤1 ∧
      exteriorLRPairedMap (Site L) ((excitationTransportOnPaired W).symm (regionalXZ (y,k) q)) =
        V*n*star V := by
  intro W₀ W y k q
  let B := regionalXZ (y,k) q
  let n := exteriorLRPairedMap (Site L) ((excitationTransportOnPaired W₀).symm B)
  obtain ⟨hLoc,hn⟩ := entropyFlowProductTester_local y k q
  refine ⟨n,hLoc,hn,?_⟩
  change exteriorLRPairedMap (Site L) ((excitationTransportOnPaired W).symm B)=V*n*star V
  rw [entropyFlow_excitation_inverse_clm]
  have he : n=W₀.conjStarAlgEquiv (Matrix.toEuclideanCLM (𝕜:=ℂ)
      ((regionalMatrixReindex (excitationQubitRegister (Site L))).symm B)) :=
    entropyFlow_excitation_inverse_clm W₀ B
  rw [he]
  ext1 x
  rfl

/-- On the actual maximally mixed path, V supplies the needed physical
excitation frame as soon as its two-way locality has been instantiated. -/
theorem entropyFlow_product_initialized_RegionalTransportFrame {L : ℕ}
    (b : Boundary) (K g : ℝ) (V : ℝ→ExteriorLROp (Site L)) (C : ℝ) {t : ℝ}
    (ht : t∈Icc (0:ℝ) 1) (hV : entropyFlowLRBothPolynomial L b V C)
    (hu : star (V t)*V t=1 ∧ V t*star (V t)=1)
    (hΩ : V t (gaussianVectorizeEquiv _ (gibbsSqrt (hamiltonian L b 0 0) (hamiltonian_isHermitian L b 0 0))) =
      gaussianVectorizeEquiv _ (gibbsSqrt (hamiltonian L b K g) (hamiltonian_isHermitian L b K g))) :
    RegionalTransportFrame b K g ((entropyFlowProductFrame L).trans (entropyFlowUnitaryIsometry (V t) hu))
      (max 1 C) := by
  apply entropyFlow_RegionalTransportFrame_of_polynomial_flow b K g _ V C ht hV hu
  · change V t (entropyFlowProductFrame L (WithLp.toLp 2 (Pi.single (0:ExcConfig (Site L)) (1:ℂ))))=_
    rw [entropyFlowProductFrame_vacuum]
    exact hΩ
  · exact entropyFlowProductTester_transport (V t) hu

end TFIMCKG
