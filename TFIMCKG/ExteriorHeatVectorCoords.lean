module
public import TFIMCKG.ExteriorHeatEnergyCap

/-! Exact Hilbert–Schmidt coordinates for the doubled physical heat. -/
@[expose] public noncomputable section
namespace TFIMCKG
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {n j : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype j]

def exteriorDoubledHeatEuclidean {Q : Matrix n n ℂ}
    (hQ : Q.IsHermitian) (p : j→Matrix n n ℂ) (t : ℝ) :
    EuclideanSpace ℂ (n×n)→L[ℂ]EuclideanSpace ℂ (n×n) :=
  let v := (gaussianVectorizeEquiv n).toContinuousLinearEquiv
  v.toContinuousLinearMap.comp ((NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p)).comp
    v.symm.toContinuousLinearMap)

theorem exteriorDoubledHeatEuclidean_apply {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) :
    exteriorDoubledHeatEuclidean hQ p t (gaussianVectorizeEquiv n X) =
      gaussianVectorizeEquiv n (NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) X) := by
  let v := (gaussianVectorizeEquiv n).toContinuousLinearEquiv
  change v (NormedSpace.exp (t • exteriorDoubledHeatGenerator hQ p) (v.symm (v X)))=_
  rw [v.symm_apply_apply]
  rfl

theorem exteriorDoubledHeatEuclidean_eq_matrix {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (t : ℝ) :
    exteriorDoubledHeatEuclidean hQ p t =
      Matrix.toEuclideanCLM (𝕜:=ℂ) (purificationHeatP (exteriorParentEuclideanMatrix hQ p) t) := by
  ext1 x
  obtain ⟨X,rfl⟩ := (gaussianVectorizeEquiv n).surjective x
  rw [exteriorDoubledHeatEuclidean_apply]
  exact (exterior_parent_vector_heat hQ p t X).symm

theorem exteriorDoubledHeatEuclidean_symmetric {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : j→Matrix n n ℂ) (hp : ∀i,(p i).IsHermitian) (hn : ∀i,‖p i‖≤1) (t : ℝ) :
    (exteriorDoubledHeatEuclidean hQ p t).toLinearMap.IsSymmetric := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  rw [exteriorDoubledHeatEuclidean_eq_matrix]
  apply IsSelfAdjoint.map
  change (purificationHeatP (exteriorParentEuclideanMatrix hQ p) t)ᴴ=_
  exact purificationHeatP_star (exteriorParentEuclideanMatrix_pos hQ p hp hn).isHermitian t

end TFIMCKG
