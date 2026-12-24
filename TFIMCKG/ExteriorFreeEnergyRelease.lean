module
public import TFIMCKG.ExteriorTheorem41

/-! Free-energy release as the supremum over all same-exterior
extensions, and its finite-volume Theorem 4.1 bound. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {i o : Type*} [Fintype i] [DecidableEq i] [Nonempty i]
  [Fintype o] [DecidableEq o] [Nonempty o]

def exteriorFeasibleEnergyDifferences
    (ρ : Matrix (i×o) (i×o) ℂ) (σ : FaithfulDensityMatrix (i×o)) : Set ℝ :=
  {x | ∃ τ : Matrix (i×o) (i×o) ℂ, τ.PosSemidef ∧ τ.trace=1 ∧
      exteriorPartialTrace τ=exteriorPartialTrace ρ ∧ x=exteriorEntropyClosed ρ σ-exteriorEntropyClosed τ σ}

def exteriorFreeEnergyRelease (ρ : Matrix (i×o) (i×o) ℂ) (σ : FaithfulDensityMatrix (i×o)) : ℝ :=
  sSup (exteriorFeasibleEnergyDifferences ρ σ)

theorem exterior_tfim_freeEnergyRelease
    (L : ℕ) (B : Finset (Site L)) (bnd : Boundary) (K g : ℝ)
    (ρ : Matrix (SpinConfig B × SpinConfig (SpinOutside B)) (SpinConfig B × SpinConfig (SpinOutside B)) ℂ)
    (hρ : ρ.PosSemidef) (hρt : ρ.trace=1)
    {η : ℝ} (hη : 0<η) (hη₁ : η≤1) :
    let e := spinRegisterSplit B
    let Q := exteriorRegisterReindex e (hamiltonian L bnd K g)
    let hQ : Q.IsHermitian := physicalEmbedding_hermitian
      (exteriorRegisterReindex e).toStarAlgHom (hamiltonian_isHermitian L bnd K g)
    let p (j : B×Fin 3) := exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)
    exteriorFreeEnergyRelease ρ (gibbsDensity Q hQ) ≤
      η+Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)*
        Real.sqrt (gaussianParentForm Q p (CFC.sqrt ρ)) := by
  intro e Q hQ p
  apply csSup_le (⟨0,ρ,hρ,hρt,rfl,(sub_self _).symm⟩ :
    (exteriorFeasibleEnergyDifferences ρ (gibbsDensity Q hQ)).Nonempty)
  rintro x ⟨τ,hτ,hτt,hm,rfl⟩
  exact exterior_tfim_theorem41 L B bnd K g ρ τ hρ hτ hρt hτt hm hη hη₁

end TFIMCKG
