module
public import TFIMCKG.ExteriorHeatVectorCoords
public import TFIMCKG.ExteriorPhysicalWordClock
import all TFIMCKG.TFIMSiteSum

/-! The independently formalized suffix energy bound uses a sum of
positive site matrices. Identify it with the exact same regional
proposal-indexed heat that appears in source compression. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators

theorem exterior_regional_doubled_parent_matrix_eq (L : ℕ) (b : Boundary) (K g : ℝ)
    (B : Finset (Site L)) :
    exteriorParentEuclideanMatrix (hamiltonian_isHermitian L b K g) (exteriorTFIMRegionalProposal L B) =
      transportRegionalParentMatrix L b K g B := by
  let hQ := hamiltonian_isHermitian L b K g
  let p := exteriorTFIMRegionalProposal L B
  have hsum := gaussianParent_linear_sum_prod hQ p
    (fun j=>pauliProposals_isHermitian L (j.1.1,j.2))
  unfold exteriorParentEuclideanMatrix transportRegionalParentMatrix
  rw [←hsum,←Finset.sum_coe_sort B]
  let M := LinearMap.toMatrix (EuclideanSpace.basisFun (TransportPhysicalIndex L) ℂ).toBasis
    (EuclideanSpace.basisFun (TransportPhysicalIndex L) ℂ).toBasis
  change M (∑ i : B, -gaussianVectorGenerator hQ (fun a : Fin 3=>p (i,a))) =
    ∑ i : B, M (-gaussianVectorGenerator hQ (fun a : Fin 3=>p (i,a)))
  rw [map_sum]

theorem exterior_tfim_euclidean_regional_heat (L : ℕ) (b : Boundary) (K g : ℝ)
    (B : Finset (Site L)) (t : ℝ) (z : EuclideanSpace ℂ (TransportPhysicalIndex L)) :
    exteriorDoubledHeatEuclidean (hamiltonian_isHermitian L b K g) (exteriorTFIMRegionalProposal L B) t z =
      transportHeatAction (purificationHeatP (transportRegionalParentMatrix L b K g B) t) z := by
  rw [exteriorDoubledHeatEuclidean_eq_matrix,exterior_regional_doubled_parent_matrix_eq]
  rfl

theorem exterior_tfim_euclidean_heat_gibbs_fixed (L : ℕ) (b : Boundary) (K g : ℝ)
    (B : Finset (Site L)) (t : ℝ) :
    let hQ := hamiltonian_isHermitian L b K g
    let Ω := gaussianVectorizeEquiv _ (gibbsSqrt _ hQ)
    exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L B) t Ω=Ω := by
  intro hQ Ω
  rw [exterior_tfim_euclidean_regional_heat L b K g B t Ω]
  exact transportRegionalHeat_fixes_gibbs L b K g B t

/-- Second half of Lemma 5.4 with the exact proposal-indexed heat. -/
theorem exterior_tfim_doubled_heat_ordered_suffix (L : ℕ) (b : Boundary) (K g : ℝ)
    (B : ℕ → Finset (Site L)) (hB : Monotone B) (t : ℕ → ℝ) (ht : ∀ j,0<t j)
    (k j : ℕ) (hkj : k<j) (z : EuclideanSpace ℂ (TransportPhysicalIndex L)) :
    let hQ := hamiltonian_isHermitian L b K g
    let P a := exteriorDoubledHeatEuclidean hQ (exteriorTFIMRegionalProposal L (B a)) (t a)
    let w := (List.range' (k+1) (j-(k+1))).foldr (fun i y=>P i y) (P j z)
    ‖w-P k w‖ ≤ Real.sqrt (t k/(2*Real.exp 1*t j))*‖z‖ := by
  intro hQ P w
  let R a := transportHeatAction (purificationHeatP (transportRegionalParentMatrix L b K g (B a)) (t a))
  have he : (fun a y=>P a y)=R := by
    funext a y
    exact exterior_tfim_euclidean_regional_heat L b K g (B a) (t a) y
  change ‖(List.range' (k+1) (j-(k+1))).foldr (fun i y=>P i y) (P j z)-
    P k ((List.range' (k+1) (j-(k+1))).foldr (fun i y=>P i y) (P j z))‖≤_
  rw [he]
  have h' (a : ℕ) (y : EuclideanSpace ℂ (TransportPhysicalIndex L)) : P a y=R a y :=
    exterior_tfim_euclidean_regional_heat L b K g (B a) (t a) y
  simp only [h']
  exact transportRegionalHeat_ordered_suffix L b K g B hB t ht k j hkj z

end TFIMCKG
