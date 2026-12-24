module
public import TFIMCKG.EntropyFlowCanonicalPairedCut
public import TFIMCKG.RegionalPairIntegral
import all TFIMCKG.RegionalPauliTwirl

/-! The proved rank-free frame consumes matching local product testers,
not arbitrary rectangular ancillary propagation and not U's reverse flow. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator Kronecker

variable {s : Type*} [Fintype s] [DecidableEq s]

theorem entropyFlow_paired_support_inverse (S : Finset s) (A : ExteriorLROp s)
    (hA : exteriorDoubledLocalCLM (S:Set s) A) :
    (exteriorLRPairedMap s).symm A∈spinCutAlgebra (excitationPairedSet S:Set (s×Bool)) := by
  let P := excitationPairedSet S
  let e := exteriorLRPairedMap s
  let E := regionalMatrixReindex (spinRegisterSplit P)
  let M := e.symm A
  have hExt (v : ↥(unitary (SpinCutMatrix (SpinOutside P)))) :
      Commute (E M) (1⊗ₖ(v:SpinCutMatrix (SpinOutside P))) := by
    let D := (1:SpinCutMatrix P)⊗ₖ(v:SpinCutMatrix (SpinOutside P))
    let B := E.symm D
    have hB₀ : B∈spinCutAlgebra ((P:Set (s×Bool))ᶜ) := spinEmbedExterior_mem P _
    have hB : exteriorDoubledLocalCLM ((S:Set s)ᶜ) (e B) := by
      have hce : excitationPairedSet Sᶜ=(excitationPairedSet S)ᶜ := by
        ext z
        simp [excitationPairedSet]
      rw [←Finset.coe_compl,←hce] at hB₀
      simpa only [Finset.coe_compl] using exterior_lr_paired_supported_to_clm Sᶜ hB₀
    have h := exterior_lr_doubled_local_disjoint_commute disjoint_compl_right hA hB
    have hc : Commute M B := by
      apply e.injective
      change e (M*B)=e (B*M)
      rw [map_mul,map_mul,show e M=A from e.apply_symm_apply A]
      exact h.eq
    simpa only [E.apply_symm_apply,B,D] using hc.map E
  obtain ⟨D,hD⟩ := regional_eq_tensor_one_of_commute_exterior (E M) hExt
  have he : M=spinEmbedInterior P D := by
    change M=E.symm (D⊗ₖ(1:SpinCutMatrix (SpinOutside P)))
    rw [←hD,E.symm_apply_apply]
  change M∈spinCutAlgebra (P:Set (s×Bool))
  rw [he]
  exact spinEmbedInterior_mem P D

/-- The physical V evolution and its literal product-reference Pauli
identifications imply precisely the power-eight matching frame. -/
theorem entropyFlow_RegionalTransportFrame_of_polynomial_flow {L : ℕ}
    (b : Boundary) (K g : ℝ) (W : TFIMExcitationFrame L)
    (V : ℝ→ExteriorLROp (Site L)) (C : ℝ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (hV : entropyFlowLRBothPolynomial L b V C)
    (hu : star (V t)*V t=1 ∧ V t*star (V t)=1)
    (hRoot : W (WithLp.toLp 2 (Pi.single (0 : ExcConfig (Site L)) (1:ℂ))) =
       gaussianVectorizeEquiv _ (gibbsSqrt (hamiltonian L b K g) (hamiltonian_isHermitian L b K g)))
    (hTester : ∀ (y : Site L) (k q : Bool), ∃ n : ExteriorLROp (Site L),
      exteriorDoubledLocalCLM ({y}:Set (Site L)) n ∧ ‖n‖≤1 ∧
      exteriorLRPairedMap (Site L) ((excitationTransportOnPaired W).symm (regionalXZ (y,k) q)) =
        V t*n*star (V t)) :
    RegionalTransportFrame b K g W (max 1 C) := by
  unfold RegionalTransportFrame
  dsimp only
  refine ⟨?_,?_⟩
  · rw [entropyGibbsFourthUnit_val,gibbsFourthRoot_mul_self]
    exact hRoot
  · intro y k q r
    let A := (excitationTransportOnPaired W).symm (regionalXZ (y,k) q)
    let e := exteriorLRPairedMap (Site L)
    obtain ⟨n,hn,hN,he⟩ := hTester y k q
    by_cases hr : 0<r
    · let S := spinLightConeBall b y r
      let D := V t*n*star (V t)
      let P := exteriorLRPairedTwirl S D
      have hh := hV ({y}:Finset (Site L)) r hr n (by simpa using hn) t ht true
      have hs : exteriorLRSpinNeighborhood b {y} r=S := by simp [exteriorLRSpinNeighborhood,S]
      have hLoc : exteriorDoubledLocalCLM (S:Set (Site L)) P := by
        simpa only [hs,ite_true] using hh.1
      refine ⟨e.symm P,entropyFlow_paired_support_inverse S P hLoc,?_⟩
      rw [←exterior_lr_pairedMap_norm,map_sub,e.apply_symm_apply,he]
      have he' : ‖D-P‖≤C*‖n‖*entropyFlowLRWeight 8 (r:ℝ) := by
        simpa only [hs,ite_true,Finset.card_singleton,Nat.cast_one,mul_one] using hh.2
      have hCN : C*‖n‖≤max 1 C := by
        by_cases hc : 0≤C
        · exact ((mul_le_mul_of_nonneg_left hN hc).trans_eq (mul_one C)).trans (le_max_right _ _)
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (norm_nonneg _)).trans (zero_le_one.trans (le_max_left _ _))
      exact he'.trans ((mul_le_mul_of_nonneg_right hCN (entropyFlowLRWeight_nonneg _ _ (Nat.cast_nonneg _))).trans_eq
        (by unfold entropyFlowLRWeight; rw [mul_one_div]))
    · have hr0 : r=0 := Nat.eq_zero_of_not_pos hr
      subst r
      refine ⟨0,(spinCutAlgebra _).zero_mem,?_⟩
      rw [sub_zero,Nat.cast_zero,add_zero,one_pow,div_one,←exterior_lr_pairedMap_norm,he]
      let Vt : ↥(unitary (ExteriorLROp (Site L))) :=
        ⟨V t,Unitary.mem_iff.mpr hu⟩
      have hv : ‖V t‖=1 := CStarRing.norm_coe_unitary Vt
      have h := (norm_mul_le (V t*n) (star (V t))).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le (V t) n) (norm_nonneg _))
      have hsv : ‖star (V t)‖=1 := (norm_star (V t)).trans hv
      rw [hsv,hv,one_mul,mul_one] at h
      exact h.trans (hN.trans (le_max_left _ _))

end TFIMCKG
