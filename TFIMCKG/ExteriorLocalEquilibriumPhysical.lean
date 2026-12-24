module
public import TFIMCKG.ExteriorLocalEquilibrium

/-! Return the local equilibrium inequality from the exact regional tensor
coordinates to the original spin basis. This permits combining the
unreindexed physical heat, screen, and tilted local test in one theorem. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m] [Nonempty m]

theorem exterior_reindex_psd (e : n ≃ m) {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (exteriorRegisterReindex e A).PosSemidef :=
  hA.submatrix e.symm

theorem exterior_reindex_sqrt_psd (e : n ≃ m) {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    CFC.sqrt (exteriorRegisterReindex e A)=exteriorRegisterReindex e (CFC.sqrt A) := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [←map_mul,CFC.sqrt_mul_sqrt_self _ hA.nonneg]
  · have hx : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
    exact (exterior_reindex_psd e hx).nonneg

open scoped Matrix.Norms.Operator in
theorem exterior_reindex_gibbs_matrix (e : n ≃ m) {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) :
    (gibbsDensity (exteriorRegisterReindex e Q)
      (physicalEmbedding_hermitian (exteriorRegisterReindex e).toStarAlgHom hQ)).matrix =
      exteriorRegisterReindex e (gibbsDensity Q hQ).matrix := by
  have hw : gibbsWeight (exteriorRegisterReindex e Q)=exteriorRegisterReindex e (gibbsWeight Q) := by
    unfold gibbsWeight
    rw [exteriorRegisterReindex_exp,map_neg]
  have hZ : partitionFunction (exteriorRegisterReindex e Q)=partitionFunction Q := by
    unfold partitionFunction
    rw [hw,exteriorRegisterReindex_trace]
  change _=_
  unfold gibbsDensity gibbsState
  simp only [hw,hZ]
  change (((partitionFunction Q)⁻¹:ℝ):ℂ) • exteriorRegisterReindex e (gibbsWeight Q) =
    exteriorRegisterReindex e ((((partitionFunction Q)⁻¹:ℝ):ℂ) • gibbsWeight Q)
  rw [map_smul]

theorem exterior_tfim_local_test_original
    (L : ℕ) (B : Finset (Site L)) (bnd : Boundary) (K g : ℝ)
    (r O : SpinCutMatrix (Site L)) (hr : r.PosSemidef) (hrt : r.trace=1) (hO : ‖O‖≤1)
    (f η : ℝ) (hη : 0<η) (hη₁ : η≤1) :
    let Q := hamiltonian L bnd K g
    let hQ := hamiltonian_isHermitian L bnd K g
    let p := exteriorTFIMRegionalProposal L B
    let e := spinRegisterSplit B
    let Q' := exteriorRegisterReindex e Q
    let hQ' := physicalEmbedding_hermitian (exteriorRegisterReindex e).toStarAlgHom hQ
    let O' := exteriorRegisterReindex e O
    exteriorTiltTestEnvelope Q' hQ' O' f →
    |((r-(gibbsDensity Q hQ).matrix)*O).trace.re| ≤
      f+Real.sqrt (2*(η+Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)*
        Real.sqrt (gaussianParentForm Q p (CFC.sqrt r)))) := by
  intro Q hQ p e Q' hQ' O' hTilt
  let r' := exteriorRegisterReindex e r
  have hp : r'.PosSemidef := exterior_reindex_psd e hr
  have htr : r'.trace=1 := (exteriorRegisterReindex_trace e _).trans hrt
  have hO' : ‖O'‖≤1 := (exteriorRegisterReindex_norm e _).le.trans hO
  have h := exterior_tfim_local_test_all_states L B bnd K g r' O' hp htr hO' f hη hη₁ hTilt
  change |((r'-(gibbsDensity Q' hQ').matrix)*O').trace.re|≤_ at h
  unfold r' O' Q' at h
  rw [exterior_reindex_gibbs_matrix e hQ,←map_sub,←map_mul,exteriorRegisterReindex_trace,
    exterior_reindex_sqrt_psd e hr,exteriorRegisterReindex_parent] at h
  exact h

end TFIMCKG
