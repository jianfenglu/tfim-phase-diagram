module

public import TFIMCKG.NewResults.Paths.MarkBound
public import TFIMCKG.NewResults.Erasure.Local
import all TFIMCKG.NewResults.Erasure.Product
import all TFIMCKG.NewResults.Erasure.Factor

/-! The exact exterior coefficient in L5905–5907. This is the
right-weighted replacement of L.4 with the same exterior matrix T. -/

public section
namespace TFIMCKG
open NormedSpace
open scoped Matrix MatrixOrder Kronecker ComplexOrder Matrix.Norms.L2Operator

theorem tfim_meshMark_insert {L : ℕ} (b : Boundary) (K g s : ℝ)
    (S : Finset (Site L)) (U : SpinCutMatrix (Site L)) (T : SpinCutMatrix (SpinOutside S)) :
    let Q := hamiltonian L b K g
    let H := Q - ∑ e ∈ spinCrossingBonds (bonds L b) S, cutBondTerm K e
    let P := regionalCompressedHamiltonian b K g S
    let θ := (gibbsDensity P (regionalCompressedHamiltonian_hermitian b K g S)).matrix
    U = exteriorRegisterReindex (spinRegisterSplit S).symm ((θ^s) ⊗ₖ T) *
      (exp (s • H) * exp ((-s) • Q)) →
    ∃ E : SpinCutMatrix (SpinOutside S),
      spinEmbedExterior S E = spinExteriorHamiltonian (bonds L b) S K g ∧
      ∀ (B : Finset (Site L)) (N : ℕ) (w : MeshRecord B N), U * tfimMeshMark b K g s B N w =
        Real.exp (-s * Real.log (partitionFunction P)) •
          (spinEmbedExterior S (T * exp (s • E)) * meshKernel B (meshSlice L b K g (s/N)) w) := by
  intro Q H P θ hu
  obtain ⟨E,_,hsplit⟩ := erasure_cut_split b K g S
  let e := spinRegisterSplit S
  have he : H = spinInteriorHamiltonian (bonds L b) S K g + spinEmbedExterior S E := by
    apply (exteriorRegisterReindex e).injective
    change exteriorRegisterReindex e H = exteriorRegisterReindex e (_ + _)
    rw [map_add, ← regionalCompressedHamiltonian_embed]
    have hin : exteriorRegisterReindex e (spinInteriorStarEmbedding S P) =
        P ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)) :=
      exteriorRegisterReindex_symm e (P ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)))
    have hout : exteriorRegisterReindex e (spinEmbedExterior S E) =
        (1 : SpinCutMatrix S) ⊗ₖ E := exteriorRegisterReindex_symm e ((1 : SpinCutMatrix S) ⊗ₖ E)
    rw [hin, hout]
    exact hsplit
  have h0 : H = spinInteriorHamiltonian (bonds L b) S K g + spinExteriorHamiltonian (bonds L b) S K g := by
    unfold H Q
    rw [sub_eq_iff_eq_add.mp (hamiltonian_sub_spinInterior L b K g S)]
    abel
  refine ⟨E,add_left_cancel (he.symm.trans h0),?_⟩
  have hcut : exteriorRegisterReindex e (exp (s • H)) = exp (s • P) ⊗ₖ exp (s • E) := by
    change exteriorRegisterReindex e H =
      P ⊗ₖ (1 : SpinCutMatrix (SpinOutside S)) + (1 : SpinCutMatrix S) ⊗ₖ E at hsplit
    rw [exteriorRegisterReindex_exp, LinearMapClass.map_smul_of_tower, hsplit,
      smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul, exp_tensor_sum]
  let c := Real.exp (-s * Real.log (partitionFunction P))
  have hθ : θ^s * exp (s • P) = c • (1 : SpinCutMatrix S) := by
    rw [gibbsDensity_rpow_exp, Matrix.smul_mul, step_cancel]
  have ht : exteriorRegisterReindex e (spinEmbedExterior S (T * exp (s • E))) =
      (1 : SpinCutMatrix S) ⊗ₖ (T * exp (s • E)) :=
    exteriorRegisterReindex_symm e ((1 : SpinCutMatrix S) ⊗ₖ (T * exp (s • E)))
  have hv : U * exp (s • Q) = c • spinEmbedExterior S (T * exp (s • E)) := by
    rw [hu, mul_assoc, mul_assoc, step_cancel, mul_one]
    apply (exteriorRegisterReindex e).injective
    change exteriorRegisterReindex e (_ * _) = exteriorRegisterReindex e (c • _)
    rw [map_mul, exteriorRegisterReindex_symm, hcut, ← Matrix.mul_kronecker_mul, hθ,
      Matrix.smul_kronecker, LinearMapClass.map_smul_of_tower, ht]
  intro B N w
  rw [tfimMeshMark, meshMark, ← mul_assoc, hv, Matrix.smul_mul]

end TFIMCKG
