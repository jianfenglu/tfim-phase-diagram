module
public import TFIMCKG.ExteriorRegionalRelaxationWindow
public import TFIMCKG.ExteriorTiltedDyadicLPPLBias
public import TFIMCKG.RegionalCompressedNestedReturn
public import TFIMCKG.RegionalHaarLocalization

/-! The tilted cut state is literally a globally tilted TFIM state after
restoring omitted spins as idle. The tilt cancels the omitted bonds and
is supported only on the physical exterior of the active proposal ball.
No LPPL premise for artificial entangled references is introduced here. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {L : ℕ}

theorem exterior_regional_spin_commutant_eq_exterior
    (W : Finset (Site L)) (V : SpinCutMatrix (Site L))
    (hV : ∀ X∈spinCutAlgebra (W:Set (Site L)),Commute V X) :
    V∈spinCutAlgebra ((W:Set (Site L))ᶜ) := by
  let e := (spinRegisterSplit W).trans (Equiv.prodComm (SpinConfig W) (SpinConfig (SpinOutside W)))
  let S := exteriorRegisterReindex e
  have he (Y : SpinCutMatrix W) : S (spinEmbedInterior W Y)=
      (1:SpinCutMatrix (SpinOutside W))⊗ₖY := by
    ext ⟨x,u⟩ ⟨y,v⟩
    change (spinEmbedInterior W Y) ((spinRegisterSplit W).symm (u,x))
      ((spinRegisterSplit W).symm (v,y))=_
    rw [spinEmbedInterior_entries,Matrix.kronecker_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rw [Matrix.kronecker_apply,mul_comm]
  have hh (Y : SpinCutMatrix (SpinOutside W)) : S (spinEmbedExterior W Y)=
      Y⊗ₖ(1:SpinCutMatrix W) := by
    ext ⟨x,u⟩ ⟨y,v⟩
    change (spinEmbedExterior W Y) ((spinRegisterSplit W).symm (u,x))
      ((spinRegisterSplit W).symm (v,y))=_
    rw [spinEmbedExterior_entries,Matrix.kronecker_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rw [Matrix.kronecker_apply,mul_comm]
  obtain ⟨B,hB⟩ := regional_eq_tensor_one_of_commute_exterior (S V) (fun Y=>by
    rw [←he (Y:SpinCutMatrix W)]
    exact (hV _ (spinEmbedInterior_mem W (Y:SpinCutMatrix W))).map S.toStarAlgHom)
  rw [←hh] at hB
  rw [S.injective hB]
  exact spinEmbedExterior_mem W B

theorem exterior_regional_compressed_tilt_actual_exterior
    (b : Boundary) (K g : ℝ) (x : Site L) (R : ℕ) (D : Finset (Site L))
    (hPad : spinLightConeBall b x (R+1)⊆D)
    (V : Matrix (SpinConfig D×SpinConfig (SpinOutside D))
      (SpinConfig D×SpinConfig (SpinOutside D)) ℂ) (hV : V.IsHermitian)
    (hExt : compressedExterior D (spinLightConeBall b x R) V) :
    let A := exteriorRegisterReindex (spinRegisterSplit D).symm
    let Q := hamiltonian L b K g
    let H := spinInteriorHamiltonian (bonds L b) D K g
    ∃F : SpinCutMatrix (Site L),∃hF : F.IsHermitian,
      F∈spinCutAlgebra ((spinLightConeBall b x R:Set (Site L))ᶜ) ∧
      (gibbsDensity (Q+F) ((hamiltonian_isHermitian L b K g).add hF)).matrix =
        A (gibbsDensity (physicalIdleEmbedding (m:=SpinConfig (SpinOutside D))
          (regionalCompressedHamiltonian b K g D)+V)
          ((physicalEmbedding_hermitian _ (regionalCompressedHamiltonian_hermitian b K g D)).add hV)).matrix := by
  intro A Q H
  let W := spinLightConeBall b x R
  let E := physicalIdleEmbedding (n:=SpinConfig D) (m:=SpinConfig (SpinOutside D))
  let QD := regionalCompressedHamiltonian b K g D
  let F := H-Q+A V
  have hF : F.IsHermitian := ((isHermitian_spinInteriorHamiltonian (bonds L b) D K g).sub
    (hamiltonian_isHermitian L b K g)).add (physicalEmbedding_hermitian A.toStarAlgHom hV)
  have hADQ : A (E QD)=H := regionalCompressedHamiltonian_embed b K g D
  have hBD : W⊆D := (regional_ball_mono b x (Nat.le_succ R)).trans hPad
  have hcom (X : SpinCutMatrix (Site L)) (hX : X∈spinCutAlgebra (W:Set (Site L))) : Commute (A V) X := by
    have hS : X∈spinCutAlgebra (D:Set (Site L)) := exterior_spinCut_mono hBD hX
    rw [←spinEmbedInterior_range] at hS
    obtain ⟨Y,hY⟩ := hS
    have he : spinInteriorStarEmbedding D Y=X := hY
    have hh := (hExt Y (he ▸ hX)).map A.toStarAlgHom
    change Commute (A V) (spinInteriorStarEmbedding D Y) at hh
    rwa [he] at hh
  refine ⟨F,hF,exterior_regional_spin_commutant_eq_exterior W F (fun X hX=>
    (spinCut_difference_commutes_ball b K g x R D hPad X hX).add_left (hcom X hX)),?_⟩
  let hR := (physicalEmbedding_hermitian E (regionalCompressedHamiltonian_hermitian b K g D)).add hV
  have he : A (E QD+V)=Q+F := by rw [map_add,hADQ];unfold F;abel
  have hh := exterior_reindex_gibbs_matrix (spinRegisterSplit D).symm hR
  change (partitionFunction (A (E QD+V)))⁻¹ • gibbsWeight (A (E QD+V))=_
    at hh
  rw [he] at hh
  exact hh

end TFIMCKG
