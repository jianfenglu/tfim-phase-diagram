module
public import TFIMCKG.ProductColumnNorm
public import TFIMCKG.ProductNumberExpectation

/-! Convert actual paired-spin approximants to the quantified tensor cuts of
the transported number theorem, preserving the rectangular column and
arbitrary input vector throughout the change of tensor layout. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator BigOperators Kronecker
variable {L : ℕ} {κ : Type*} [Fintype κ]

theorem excitationCuts_from_paired (S : Finset (Site L))
    (K : κ→Matrix (ExcConfig (Site L)) (ExcConfig (Site L)) ℂ)
    (B : κ→SpinCutMatrix (excitationPairedSet S)) (c : ℝ) (hc : 0≤c)
    (h : ‖regionalKrausColumn (fun j=>regionalMatrixReindex (excitationQubitRegister (Site L)) (K j)-
      spinEmbedInterior (excitationPairedSet S) (B j))‖≤c) :
    let e := (excitationSplit S).symm
    ∃ T : κ→Matrix (ExcConfig S) (ExcConfig S) ℂ,∀z,
      excitationColumnMass (fun j=>(K j).submatrix e e - (T j ⊗ₖ (1 : Matrix (ExcConfig (SpinOutside S)) _ ℂ))) z
      ≤ c^2*excitationVectorMass z := by
  intro e
  let E := regionalMatrixReindex (excitationQubitRegister (Site L))
  let F := regionalMatrixReindex (excitationSplit S)
  choose T hT using fun j=>excitationPairedCut S (B j)
  refine ⟨T, (excitationColumnMass_le_iff_opNorm _ c hc).mpr ?_⟩
  let V j := E (K j)-spinEmbedInterior (excitationPairedSet S) (B j)
  have heq (j : κ) :
      (K j).submatrix e e-(T j ⊗ₖ (1 : Matrix (ExcConfig (SpinOutside S)) _ ℂ)) =
        F (E.symm (V j)) := by
    rw [←hT j]
    change F (K j)-F (E.symm (spinEmbedInterior _ (B j)))=F (E.symm (E (K j)-spinEmbedInterior _ (B j)))
    rw [map_sub,E.symm_apply_apply,map_sub]
  simp_rw [heq]
  rw [transportColumn_norm,transportColumn_norm]
  exact h

end TFIMCKG
