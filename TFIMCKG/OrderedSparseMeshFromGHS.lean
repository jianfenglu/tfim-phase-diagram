module
public import TFIMCKG.OrderedMeshIsingFields

/-! The actual sparse/full line response comparison on every finite
canonical mesh. The only recalled theorem is finite Ising GHS in its
standard third-truncated-correlation form. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter
open scoped Classical

theorem orderedSparseMeshGHS_of_finite_GHS (v g : ℝ) (hv : 0≤v) (hg : 0<g)
    (hGHS : OrderedFiniteFerromagneticIsingGHS) : OrderedSparseMeshGHS v g := by
  intro R k pos t s ht hts
  apply Eventually.of_forall
  intro M
  let V := OrderedRectSite (2*R) (2*R)
  let E := OrderedRectBond (2*R) (2*R)
  let J := fun _ : E=>v
  let src := graphFKSrc (M:=M) (orderedRectBondSrc (n:=2*R) (h:=2*R))
  let dst := graphFKDst (M:=M) (orderedRectBondDst (n:=2*R) (h:=2*R))
  let P := graphFKCoupling (V:=V) M J g
  let L := orderedCanonicalLine R
  let W := criticalExitInner R
  let Hs := orderedSparseCanonicalLineField R k pos t
  let a := orderedMeshSiteField M L Hs
  let b := orderedMeshSiteField M L (fun _=>s)
  let B := orderedMeshSiteField M W (fun _=>v)
  have ha : ∀ z,0≤a z := orderedMeshSiteField_nonneg M L Hs
    (fun j=>(orderedSparseCanonicalLineField_nonneg_le ht hts j).1)
  have hab : ∀ z,a z≤b z := orderedMeshSiteField_mono M L Hs (fun _=>s)
    (fun j=>(orderedSparseCanonicalLineField_nonneg_le ht hts j).2)
  have hB : ∀ z,0≤B z := orderedMeshSiteField_nonneg M W (fun _=>v) (fun _=>hv)
  have hP := graphFKCoupling_nonneg (V:=V) M J g hg (fun _=>hv)
  have hh := ordered_ising_boundary_response_between_fields hGHS src dst P a b B hP ha hab hB
    (criticalBoxCenter R,0)
  unfold orderedCanonicalMeshLineResponse
  simp_rw [orderedLocalGhostMeshMean_as_Ising,orderedMeshSiteField_sum]
  exact hh

end TFIMCKG
