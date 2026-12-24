module
public import TFIMCKG.DisorderedTraceOrderedPath
/-! Discharge the matrix-only input to the physical signed-worldline
variation bound. All retained hypotheses are literal operator support,
Hermiticity and a nonnegative transverse field. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator Kronecker Topology

variable {L : ℕ}

theorem disorderedMeshFlip_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ℝ) :
    (disorderedMeshFlip ι g).IsHermitian := by
  unfold disorderedMeshFlip
  apply Matrix.IsHermitian.smul
  · induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a S hS ih => rw [Finset.sum_insert hS]; exact Matrix.IsHermitian.add (pauliX_conjTranspose a) ih
  · simp [IsSelfAdjoint]

theorem disorderedMeshDiagonal_hermitian (bnd : Boundary) (U : Finset (Site L)) (K g : ℝ)
    (V : SpinCutMatrix (SpinOutside U)) (hV : V.IsHermitian) (a : SpinConfig U) :
    (disorderedMeshDiagonal bnd U K g V a).IsHermitian := by
  apply Matrix.IsHermitian.sub _ hV
  apply Matrix.IsHermitian.add _ (disorderedMeshFlip_hermitian g)
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  unfold IsSelfAdjoint
  funext x
  simp

theorem disorderedPhysicalHermitian_of_exterior (bnd : Boundary) (U : Finset (Site L))
    (K g : ℝ) (V : SpinCutMatrix (SpinOutside U)) (hV : V.IsHermitian) :
    (hamiltonian L bnd K g+spinEmbedExterior U V).IsHermitian := by
  apply (hamiltonian_isHermitian _ _ _ _).add
  let E := exteriorRegisterReindex (disorderedMeshRegister U)
  let Q := spinEmbedExterior U V
  have hEq : E Q = V ⊗ₖ (1:SpinCutMatrix U) := disorderedRegister_reindex_exterior U V
  change star Q=Q
  apply E.injective
  change E (star Q)=E Q
  rw [map_star,hEq]
  ext x y
  change star ((V ⊗ₖ (1:SpinCutMatrix U)) y x) = (V ⊗ₖ (1:SpinCutMatrix U)) x y
  rw [Matrix.kronecker_apply,Matrix.kronecker_apply,star_mul]
  have h (x y : SpinConfig (SpinOutside U)) : star (V y x)=V x y :=
    congrArg (fun X : SpinCutMatrix (SpinOutside U)=>X x y) hV.eq
  rw [h,Matrix.one_apply,Matrix.one_apply]
  by_cases hxy : x.2=y.2 <;> simp [hxy,Ne.symm,eq_comm]

theorem disorderedPhysicalBlockMeanBound_of_hermitian (bnd : Boundary) (U : Finset (Site L))
    (K g : ℝ) (V : SpinCutMatrix (SpinOutside U)) (hV : V.IsHermitian) (M : ℕ) :
    disorderedPhysicalBlockMeanBound bnd U K g V M := by
  intro w D t
  let B := fun j : Fin (M+1)=>disorderedMeshDiagonal bnd U K g V (w j)
  have hx : (fun _ : Fin (M+1)=>t)∈stdSimplex ℝ (Fin (M+1)) := by
    refine ⟨fun j=>by dsimp [t]; positivity,?_⟩
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)
  have h := disorderedTrace_hermitian_product_le_arithmetic B
    (fun j=>disorderedMeshDiagonal_hermitian bnd U K g V hV (w j)) _ hx
  have hTrace : disorderedMeshExteriorWeight (fun a=>exp (t • disorderedMeshDiagonal bnd U K g V a)) w =
      disorderedTraceMatrixProduct B (fun _=>(t:ℂ)) :=
    (disorderedOrderedProduct_trace M (fun j=>exp (t • B j))).symm
  rw [hTrace]
  exact h.trans_eq (Finset.mul_sum _ _ _).symm

theorem disorderedPhysicalMesh_normalized_variation_of_hermitian (bnd : Boundary)
    (U : Finset (Site L)) (K g : ℝ) (hg : 0≤g)
    (V : SpinCutMatrix (SpinOutside U)) (hV : V.IsHermitian)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ M : ℕ in atTop,
      let t := ((M:ℝ)+1)⁻¹
      let D := disorderedMeshDiagonal bnd U K g V
      (∑ w : Fin (M+1)→SpinConfig U, ‖(disorderedMeshTransverseWeight
        (exp (t • disorderedMeshFlip U g)) w * disorderedMeshExteriorWeight
        (fun a=>exp (t • D a)) w) / disorderedPhysicalTraceMesh bnd U K g V M‖) ≤
        (1+ε)*Real.cosh g ^ U.card := by
  apply disorderedPhysicalMesh_normalized_variation bnd U K g hg V _
    (disorderedPhysicalHermitian_of_exterior bnd U K g V hV)
    (disorderedPhysicalBlockMeanBound_of_hermitian bnd U K g V hV) ε hε
  apply Matrix.IsHermitian.neg
  unfold Matrix.IsHermitian
  rw [Matrix.blockDiagonal_conjTranspose]
  congr 1
  funext a
  exact (disorderedMeshDiagonal_hermitian bnd U K g V hV a).eq

end TFIMCKG
