module
public import TFIMCKG.ExteriorRegionalGaussianProduction
public import TFIMCKG.RegionalCompressedExterior

/-! Independent Pauli-label restriction in the nonnegative parent sum.
No entropy-production monotonicity is assumed or needed. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
variable {n j k : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j] [Fintype k]

theorem exterior_regional_parent_restrict (Q Y : Matrix n n ℂ)
    (p : k→Matrix n n ℂ) (e : j↪k) :
    gaussianParentForm Q (fun i=>p (e i)) Y≤gaussianParentForm Q p Y := by
  classical
  unfold gaussianParentForm
  rw [←Finset.sum_map (f := fun i => gaussianParentProposalForm Q (p i) Y) (e := e)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _=>gaussianParentProposalForm_nonneg Q (p i) Y)

variable {L : ℕ} {a : Type*} [Fintype a] [DecidableEq a] [Nonempty a]

theorem exterior_regional_compressed_production_restrict (b : Boundary) (K g : ℝ)
    (D U W : Finset (Site L)) (hUD : U⊆D) (hWU : W⊆U)
    (ρ : FaithfulDensityMatrix (SpinConfig D×a)) :
    let J := physicalIdleEmbedding (n:=SpinConfig D) (m:=a)
    let Q := J (regionalCompressedHamiltonian b K g D)
    let hQ := physicalEmbedding_hermitian J (regionalCompressedHamiltonian_hermitian b K g D)
    let p (i : U×Fin 3) := J (regionalCompressedPauli D i.1.1 (hUD i.1.2) i.2)
    let q (i : W×Fin 3) := J (regionalCompressedPauli D i.1.1 (hUD (hWU i.1.2)) i.2)
    gaussianParentForm Q q (CFC.sqrt ρ.matrix)≤gaussianEntropyProduction hQ p ρ := by
  intro J Q hQ p q
  let e : (W×Fin 3) ↪ (U×Fin 3) := {
    toFun := fun i=> (⟨i.1.1,hWU i.1.2⟩,i.2)
    inj' := by rintro ⟨⟨x,hx⟩,i⟩ ⟨⟨y,hy⟩,j⟩ he; cases he; rfl}
  have hp (i : U×Fin 3) : (p i).IsHermitian :=
    physicalEmbedding_hermitian J (regionalCompressedPauli_hermitian D _ _ _)
  exact (exterior_regional_parent_restrict Q (CFC.sqrt ρ.matrix) p e).trans
    (exterior_regional_gaussian_production_ge_parent hQ p hp ρ)

end TFIMCKG
