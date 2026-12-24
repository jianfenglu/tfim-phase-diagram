module
public import TFIMCKG.CriticalGaussianPairedCutSupport
public import TFIMCKG.PhysicalLightConeSignal
import all TFIMCKG.ExteriorLRPairedSupport

/-! The observable in the phase proof is the exact existing
magnetic readout, not a surrogate chosen to suit the light cone. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical Kronecker Matrix Matrix.Norms.L2Operator
variable {L : ℕ}

theorem criticalPhysicalMagneticRead_eq_paired (x : Site L) :
    physicalMagneticRead x=exteriorLRPairedMap (Site L) (pauliZ (x,true)) := by
  apply orderedParentCoordinateEquiv.injective
  change orderedParentCoordinateEquiv (orderedParentCoordinateEquiv.symm (orderedMagneticSign x))=
    orderedParentCoordinateEquiv (exteriorLRPairedMap (Site L) (pauliZ (x,true)))
  rw [StarAlgEquiv.apply_symm_apply]
  change orderedMagneticSign x=orderedPairSwap
    ((Matrix.toEuclideanCLM (𝕜:=ℂ)).symm
      (Matrix.toEuclideanCLM (𝕜:=ℂ)
        (regionalMatrixReindex (physicalDoubledRegister (Site L)) (pauliZ (x,true)))))
  rw [StarAlgEquiv.symm_apply_apply,exterior_lr_paired_z_reindex x true, ite_eq_left rfl]
  ext u v
  rw [orderedPairSwap_apply]
  have hd : (u.2=v.2 ∧ u.1=v.1) ↔ u=v := by
    constructor
    · exact fun h=>Prod.ext h.2 h.1
    · rintro rfl
      exact ⟨rfl,rfl⟩
  by_cases h : u=v
  · subst v
    simp [orderedMagneticSign,witnessLeft,Matrix.kroneckerMap_apply,pauliZ]
  · simp [orderedMagneticSign,witnessLeft,Matrix.kroneckerMap_apply,Matrix.one_apply,pauliZ,h]
    by_cases h₂ : u.2=v.2
    · have h₁ : u.1≠v.1 := fun he=>h (hd.mp ⟨h₂,he⟩)
      simp [h₂,h₁]
    · simp [h₂]

theorem criticalPhysicalMagneticRead_support (x : Site L) :
    exteriorDoubledLocalCLM ({x}:Set (Site L)) (physicalMagneticRead x) := by
  rw [criticalPhysicalMagneticRead_eq_paired]
  have h := exterior_lr_paired_supported_to_clm ({x}:Finset (Site L))
    (pauliZ_mem_spinCutAlgebra (Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self x,Finset.mem_univ true⟩) :
      pauliZ (x,true)∈spinCutAlgebra (excitationPairedSet ({x}:Finset (Site L)):Set _))
  simpa only [Finset.coe_singleton] using h

end TFIMCKG
