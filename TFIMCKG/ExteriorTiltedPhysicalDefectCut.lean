module
public import TFIMCKG.ExteriorTiltedWeylNumberBasis
public import TFIMCKG.ExteriorLRGibbsFlow
public import TFIMCKG.ExteriorTiltedStepGronwall
import all TFIMCKG.RegionalPauliTwirl

/-! The exact physical transported excitation supplies the Hermitian
observable and its paired matrix cut for (6.6), not just a doubled CLM
witness. It follows from the same LR flow and same Pauli twirl. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix Matrix.Norms.L2Operator Kronecker
variable {s : Type*} [Fintype s] [DecidableEq s]

theorem exterior_lr_paired_twirl_preimage_supported (S : Finset s)
    (A : ExteriorSpinHilbert s→L[ℂ]ExteriorSpinHilbert s) :
    (exteriorLRPairedMap s).symm (exteriorLRPairedTwirl S A)∈
      spinCutAlgebra (excitationPairedSet S:Set (s×Bool)) := by
  let P := excitationPairedSet S
  let e := exteriorLRPairedMap s
  let u := exteriorLRPairedOutsideGenerators S
  let l := exteriorLRPairedOutsideWordList S
  let B := exteriorLRPauliTwirl u (e.symm A) l
  have hu2 (a : SpinOutside P×Bool) : u a*u a=1 := by
    rcases a with ⟨x,k⟩
    cases k
    · exact (pow_two (pauliX x.1)).symm.trans (pauliX_sq x.1)
    · exact pauliZ_mul_self _
  have hpair (a b : SpinOutside P×Bool) :
      Commute (u a) (u b) ∨ u a*u b=-(u b*u a) :=
    qt_xz_pair a.1.1 b.1.1 a.2 b.2
  have hComm (a : SpinOutside P×Bool) : Commute B (u a) :=
    exterior_lr_pauli_twirl_commutes u (e.symm A) l hu2 hpair a (by simp [l,exteriorLRPairedOutsideWordList])
  let E := regionalMatrixReindex (spinRegisterSplit P)
  have hExt (v : ↥(unitary (SpinCutMatrix (SpinOutside P)))) :
      Commute (E B) ((1:SpinCutMatrix P)⊗ₖ(v:SpinCutMatrix (SpinOutside P))) := by
    let D := (1:SpinCutMatrix P)⊗ₖ(v:SpinCutMatrix (SpinOutside P))
    have hD : E.symm D∈spinCutAlgebra ((↑P:Set (s×Bool))ᶜ) := spinEmbedExterior_mem P _
    have h : Commute B (E.symm D) := by
      apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hD
      rintro _ ⟨x,hx,rfl|rfl⟩
      · exact hComm (⟨x,hx⟩,false)
      · exact hComm (⟨x,hx⟩,true)
    simpa only [E.apply_symm_apply] using h.map E
  obtain ⟨D,hD⟩ := regional_eq_tensor_one_of_commute_exterior (E B) hExt
  have he : B=spinEmbedInterior P D := by
    change B=E.symm (D⊗ₖ(1:SpinCutMatrix (SpinOutside P)))
    rw [←hD,E.symm_apply_apply]
  change e.symm (e B) ∈ _
  rw [e.symm_apply_apply]
  rw [he]
  exact spinEmbedInterior_mem P D

theorem exterior_tilt_vacuum_complement_star {L : ℕ} (i : Site L) :
    star (exteriorTiltVacuumComplement i)=exteriorTiltVacuumComplement i := by
  apply (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_).star_eq
  intro v w
  let B := exteriorTiltProductONB (Site L)
  let P := Matrix.toEuclideanCLM (𝕜:=ℂ) (excitationSiteProjector i)
  have hP : IsSelfAdjoint P :=
    (excitationSiteProjector_hermitian i).isSelfAdjoint.map
      (Matrix.toEuclideanCLM (n:=ExcConfig (Site L)) (𝕜:=ℂ))
  change inner ℂ (exteriorTiltVacuumComplement i v) w=inner ℂ v (exteriorTiltVacuumComplement i w)
  rw [exterior_tilt_number_site_physical,exterior_tilt_number_site_physical]
  rw [← B.repr.inner_map_map (B.repr.symm (P (B.repr v))) w,
    ← B.repr.inner_map_map v (B.repr.symm (P (B.repr w)))]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP _ _

set_option maxHeartbeats 800000 in
theorem exterior_tilted_physical_defect_cut {L : ℕ}
    (b : Boundary) (i : Site L) (r : ℕ) (hr : 0<r)
    (U : ℝ→ExteriorLROp (Site L)) (C α t : ℝ) (hC : 0≤C) (hα : 0<α)
    (hU : exteriorLRBothOrientations L b U C α)
    (ht : t∈Icc (0:ℝ) 1) (hUU : star (U t)*U t=1) :
    let D := U t*exteriorTiltVacuumComplement i*star (U t)
    let O := (exteriorLRPairedMap (Site L)).symm D
    let O₀ := (exteriorLRPairedMap (Site L)).symm
      (exteriorLRPairedTwirl (spinLightConeBall b i r) D)
    let δ := C*Real.exp (-α*Real.sqrt (Real.sqrt (r:ℝ)))
    O.IsHermitian ∧ O₀∈spinCutAlgebra
        (excitationPairedSet (spinLightConeBall b i r):Set (Site L×Bool)) ∧
      ‖D‖≤1 ∧ ‖O-O₀‖≤δ ∧ ‖O₀‖≤1+δ := by
  intro D O O₀ δ
  let e := exteriorLRPairedMap (Site L)
  let n := exteriorTiltVacuumComplement i
  have hDstar : star D=D := by
    simp only [D,star_mul,star_star,exterior_tilt_vacuum_complement_star,mul_assoc]
  have hO : O.IsHermitian := by
    change star (e.symm D)=e.symm D
    apply e.injective
    have he : e (e.symm D)=D := e.apply_symm_apply D
    calc
      _ = star (e (e.symm D)) := map_star e.toStarAlgHom (e.symm D)
      _ = _ := (congrArg star he).trans (hDstar.trans he.symm)
  have hNormU : ‖U t‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [exterior_tilt_norm_of_unitary_apply (U t) v hUU,one_mul]
  have hNormD : ‖D‖≤1 := by
    unfold D
    apply (norm_mul_le _ _).trans
    have hstar : ‖star (U t)‖=‖U t‖ := norm_star (U t)
    rw [hstar]
    exact (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_one₀ hNormU (norm_nonneg _) (exterior_tilt_vacuum_complement_norm i))) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hNormU)
  have hLocal := hU ({i}:Finset (Site L)) r hr n
    (by simpa [n] using exterior_tilt_vacuum_complement_local i) t ht true
  have hBall : exteriorLRSpinNeighborhood b {i} r=spinLightConeBall b i r := by
    simp [exteriorLRSpinNeighborhood]
  have hErr : ‖D-exteriorLRPairedTwirl (spinLightConeBall b i r) D‖≤
      C*‖n‖*Real.exp (-α*Real.sqrt (Real.sqrt (r:ℝ))) := by
    simpa only [ite_true,hBall,Finset.card_singleton,Nat.cast_one,mul_one] using hLocal.2
  have hδ : ‖O-O₀‖≤δ := by
    rw [←exterior_lr_pairedMap_norm]
    change ‖e (O-O₀)‖≤δ
    rw [map_sub]
    change ‖e (e.symm D)-e (e.symm (exteriorLRPairedTwirl (spinLightConeBall b i r) D))‖≤δ
    simp only [e.apply_symm_apply]
    apply hErr.trans
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (exterior_tilt_vacuum_complement_norm i) hC).trans_eq (mul_one _))
      (Real.exp_pos _).le
  have hO' : ‖O‖≤1 := by rw [←exterior_lr_pairedMap_norm]; simpa [O,e] using hNormD
  refine ⟨hO,exterior_lr_paired_twirl_preimage_supported _ _,hNormD,hδ,?_⟩
  calc
    ‖O₀‖=‖O-(O-O₀)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖O‖+‖O-O₀‖ := norm_sub_le ..
    _ ≤ _ := add_le_add hO' hδ

end TFIMCKG
