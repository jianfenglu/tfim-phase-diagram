module
public import TFIMCKG.OrderedAnnulusReferencePhysicalRadial
public import TFIMCKG.OrderedAnnulusMeshEquilibriumSupplier
public import TFIMCKG.OrderedCenteredTrotterSupRange
public import TFIMCKG.OrderedFKRegisteredSlice
public import TFIMCKG.OrderedFKUniformWireRelabel

/-! Conditional uniqueness in the actual periodic comparison box,
as opposed to an estimate on an unrelated finite square. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Classical

theorem orderedAnnulusReference_physical_wire (B M n : ℕ) (K g δ : ℝ)
    (hLocal : OrderedUniformWireUpper (orderedAnnulusSquareS B M) (orderedAnnulusSquareD B M)
      (orderedAnnulusSquareK B M K g) (orderedAnnulusSquareFailureIndicator B M n) δ) :
    OrderedUniformWireUpper (@fkTrotterSrc (2*B+1) M .free) fkTrotterDst
      (fkTrotterCoupling K g)
      (orderedRegisteredIndicator (orderedFKRadialTwoArmFailure fkTrotterSrc fkTrotterDst
        (orderedTrotterSupMetric .free (criticalBoxCenter B,0)) · n)) δ := by
  let e := orderedRectSquareMeshEquiv (2*B) M
  apply orderedFKUniformWire_relabel_inner e _ _ fkTrotterSrc fkTrotterDst
    (orderedRectSquareMesh_incidence (2*B) M) _ _ (orderedRectSquareMesh_strength (2*B) M K g)
    (orderedAnnulusSquareFailureIndicator B M n) _ _ δ hLocal
  intro w
  unfold orderedAnnulusSquareFailureIndicator orderedRegisteredIndicator
  by_cases h : orderedAnnulusSquareFail B M n (w∘e)
  · simp [h,(orderedAnnulusSquareFail_iff_physical_radial B M n w).mp h]
  · have h' := (orderedAnnulusSquareFail_iff_physical_radial B M n w).not.mp h
    simp [h,h']

end TFIMCKG
