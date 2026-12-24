module
public import TFIMCKG.ExteriorTiltedPhysicalCor63
public import TFIMCKG.ExteriorGapAbsorption
public import TFIMCKG.ExteriorCoarseNumberShells

/-! Literal physical numerator and physical regional diffusion losses in
Proposition 6.2. The only remaining input to absorption is the corrected
finite coarse-shell bound on the transported heat-filtered defect. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
variable {L : ℕ}

theorem exterior_tilted_physical_local_heat_loss (b : Boundary) (K g : ℝ)
    (R : ℕ) (t : ℝ) (ht : 0≤t) (Y : SpinCutMatrix (Site L)) :
    let Q := hamiltonian L b K g
    let hQ := hamiltonian_isHermitian L b K g
    let x := gaussianVectorizeEquiv _ Y
    let P i := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L (spinLightConeBall b i R)) t
    (∑ i : Site L,‖x-P i x‖^2)≤
      t*(((2*R+1)^2:ℕ):ℝ)*gaussianParentForm Q (pauliProposals L) Y := by
  intro Q hQ x P
  let e (j : Site L) := ∑ a : Fin 3,gaussianParentProposalForm Q (pauliProposals L (j,a)) Y
  have he (j : Site L) : 0≤e j := by
    unfold e
    exact Finset.sum_nonneg fun a _=>gaussianParentProposalForm_nonneg _ _ _
  have h (i : Site L) : ‖x-P i x‖^2≤t*(∑ j∈spinLightConeBall b i R,e j) := by
    let B := spinLightConeBall b i R
    let p := exteriorTFIMRegionalProposal L B
    have hp (a : B×Fin 3) : (p a).IsHermitian := pauliProposals_isHermitian L _
    have hn (a : B×Fin 3) : ‖p a‖≤1 := norm_pauliProposals_spectral_le ..
    have h₀ := transportHeatAction_loss (exteriorParentEuclideanMatrix_pos hQ p hp hn) t ht x
    rw [exterior_parent_vector_heat hQ p t Y,exterior_parent_vector_energy hQ p hp Y,
      ←exteriorDoubledHeatEuclidean_apply] at h₀
    apply h₀.trans_eq
    congr 1
    unfold gaussianParentForm e
    rw [Fintype.sum_prod_type, ←Finset.sum_coe_sort B]
    rfl
  apply (Finset.sum_le_sum (fun i _=>h i)).trans
  rw [←Finset.mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht
  have hS : gaussianParentForm Q (pauliProposals L) Y=∑ j,e j := by
    unfold gaussianParentForm e
    exact Fintype.sum_prod_type _
  rw [hS]
  exact exterior_gap_spatial_overlap b R e he

theorem exterior_tilt_weyl_zero_gibbs (L : ℕ) :
    exteriorTiltProductONB (Site L) (0:ExcConfig (Site L))=
      gaussianVectorizeEquiv _ (gibbsSqrt (0:SpinCutMatrix (Site L)) Matrix.isHermitian_zero) := by
  have hLabel : exteriorTiltProductLabel (Site L) (0:ExcConfig (Site L))=
      ((fun _=>false),(fun _=>false)) := by
    apply Prod.ext <;> funext i <;> rfl
  have hW : exteriorWeyl (fun _ : Site L=>false) (fun _ : Site L=>false)=
      (1:SpinCutMatrix (Site L)) := by
    have h (v : SpinConfig (Site L)) : exteriorSpinXor (fun _=>false) v=v := by
      funext i
      cases hv : v i <;> simp [exteriorSpinXor,hv]
    ext u v
    classical
    simp [exteriorWeyl,h,exteriorWalsh,Matrix.one_apply]
  unfold exteriorTiltProductONB
  rw [OrthonormalBasis.reindex_apply,Equiv.symm_symm,hLabel,exterior_tilt_weyl_onb_eval]
  unfold exteriorTiltWeylVector exteriorTiltWeylScale gibbsSqrt gibbsWeight partitionFunction
  simp only [hW,smul_zero,neg_zero,NormedSpace.exp_zero,Matrix.trace_one,Complex.natCast_re]
  rw [←Complex.coe_smul,map_smul]
  have hZ : gibbsWeight (0:SpinCutMatrix (Site L))=1 := by simp [gibbsWeight]
  rw [hZ,Matrix.trace_one,Complex.natCast_re]

set_option maxHeartbeats 1300000 in
theorem exterior_tilt_number_mass_exact (L : ℕ) (y : ExteriorSpinHilbert (Site L)) :
    let B := exteriorTiltProductONB (Site L)
    ∑ i : Site L,‖exteriorTiltVacuumComplement i y‖^2=
      excitationNumberMass excitationSites (WithLp.ofLp (B.repr y)) := by
  intro B
  let v := B.repr y
  have h (i : Site L) : ‖exteriorTiltVacuumComplement i y‖^2=
      ∑ z : ExcConfig (Site L),if z i≠0 then ‖v z‖^2 else 0 := by
    rw [exterior_tilt_number_site_physical,LinearIsometryEquiv.norm_map]
    change ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (excitationSiteProjector i) v‖^2=_
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro z _
    change ‖((excitationSiteProjector i).mulVec (WithLp.ofLp v)) z‖^2=_
    rw [excitationSiteProjector,Matrix.mulVec_diagonal]
    by_cases hz : z i=0 <;> simp [hz]
  simp_rw [h]
  rw [Finset.sum_comm]
  unfold excitationNumberMass
  apply Finset.sum_congr rfl
  intro z _
  change (∑ i : Site L,if z i≠0 then ‖v z‖^2 else 0)=((excitationSites z).card:ℝ)*‖v z‖^2
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rfl

theorem exterior_tilt_number_controls_norm (L : ℕ) (y : ExteriorSpinHilbert (Site L))
    (hy : inner ℂ (gaussianVectorizeEquiv _ (gibbsSqrt (0:SpinCutMatrix (Site L)) Matrix.isHermitian_zero)) y=0) :
    ‖y‖^2≤∑i : Site L,‖exteriorTiltVacuumComplement i y‖^2 := by
  let B := exteriorTiltProductONB (Site L)
  let z := B.repr y
  have h0 : z (0:ExcConfig (Site L))=0 := by
    change B.repr y 0=0
    rw [B.repr_apply_apply]
    exact (by simpa only [B,exterior_tilt_weyl_zero_gibbs] using hy)
  rw [exterior_tilt_number_mass_exact]
  change ‖y‖^2≤excitationNumberMass excitationSites (WithLp.ofLp z)
  rw [←B.repr.norm_map y]
  change ‖z‖^2≤_
  rw [EuclideanSpace.norm_sq_eq]
  unfold excitationNumberMass
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : w=0
  · subst w
    simp [h0]
  · have he : 1≤(excitationSites w).card := by
      apply Finset.card_pos.mpr
      obtain ⟨i,hi⟩ : ∃i,w i≠0 := by by_contra! hh; exact hw (funext hh)
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    exact (one_mul (‖z w‖^2)).symm.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (sq_nonneg _))

end TFIMCKG
