module
public import TFIMCKG.DisorderedWorldlineConditional
public import TFIMCKG.DisorderedWorldlinePinching
/-! The finite Gibbs trace identifies the actual complex exterior weight
normalizer. The conditional law on the interior is independent of the
arbitrary exterior Hermitian perturbation. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace
open scoped BigOperators Classical Matrix Matrix.Norms.Operator Kronecker Topology

variable {L : ℕ}

def disorderedPhysicalTraceMesh (bnd : Boundary) (U : Finset (Site L)) (K g : ℝ)
    (V : SpinCutMatrix (SpinOutside U)) (M : ℕ) : ℂ :=
  let t := ((M:ℝ)+1)⁻¹
  ((exp (t • Matrix.blockDiagonal (disorderedMeshDiagonal bnd U K g V)) *
    exp (t • ((1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g)))^(M+1)).trace

theorem disorderedPhysicalTraceMesh_tendsto (bnd : Boundary) (U : Finset (Site L)) (K g : ℝ)
    (V : SpinCutMatrix (SpinOutside U)) :
    Tendsto (disorderedPhysicalTraceMesh bnd U K g V) atTop
      (𝓝 (exp (-(hamiltonian L bnd K g+spinEmbedExterior U V))).trace) := by
  have h := disorderedMesh_partition_tendsto (Matrix.blockDiagonal (disorderedMeshDiagonal bnd U K g V))
    ((1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g)
  change Tendsto (disorderedPhysicalTraceMesh bnd U K g V) atTop _ at h
  rw [←disorderedMeshPhysical_exponent bnd U K g V,
    ←exteriorRegisterReindex_exp,exteriorRegisterReindex_trace] at h
  exact h

theorem disorderedPhysicalTraceMesh_eq_mass (bnd : Boundary) (U : Finset (Site L)) (P : Finset U)
    (hSep : ∀ e∈disorderedTouchedBonds bnd (P.image Subtype.val), e⊆U) (K g : ℝ)
    (V : SpinCutMatrix (SpinOutside U)) (M : ℕ) :
    let t := ((M:ℝ)+1)⁻¹
    disorderedPhysicalTraceMesh bnd U K g V M =
      disorderedWorldlineMass
        (disorderedPhysicalCondWeight (M:=M) bnd U P K g t)
        (disorderedPhysicalExteriorFactor bnd U P K g t V) := by
  intro t
  change ((exp (t • Matrix.blockDiagonal (disorderedMeshDiagonal bnd U K g V)) *
    exp (t • ((1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g)))^(M+1)).trace = _
  rw [disorderedMeshPhysical_transfer bnd U K g V t,disorderedMesh_trace_sum]
  change (∑ w : Fin (M+1)→SpinConfig U, _) = _
  let e := (disorderedPathJoinEquiv P M).trans (Equiv.prodComm _ _)
  let W := disorderedPhysicalCondWeight (M:=M) bnd U P K g t
  let C := disorderedPhysicalExteriorFactor (M:=M) bnd U P K g t V
  have hEq : (∑ w : Fin (M+1)→SpinConfig U,
      disorderedMeshTransverseWeight (exp (t • disorderedMeshFlip U g)) w *
        disorderedMeshExteriorWeight (fun a=>exp (t • disorderedMeshDiagonal bnd U K g V a)) w) =
       ∑ ab : (Fin (M+1)→SpinConfig (SpinOutside P)) × (Fin (M+1)→SpinConfig P),
        ((W ab.2 ab.1:ℝ):ℂ)*C ab.1 := by
    apply Fintype.sum_equiv e
    intro w
    have hw : disorderedPathJoin P (e w).2 (e w).1=w := (disorderedPathJoinEquiv P M).symm_apply_apply w
    conv_lhs => rw [←hw]
    exact disorderedPhysical_mesh_weight_factor bnd U P hSep K g t V (e w).2 (e w).1
  rw [hEq,Fintype.sum_prod_type]
  unfold disorderedWorldlineMass disorderedWorldlineQ
  apply Finset.sum_congr rfl
  intro b _
  rw [Complex.ofReal_sum,Finset.sum_mul]

theorem disorderedPhysicalTraceMesh_eventually_nonzero (bnd : Boundary) (U : Finset (Site L))
    (K g : ℝ) (V : SpinCutMatrix (SpinOutside U))
    (hV : (hamiltonian L bnd K g+spinEmbedExterior U V).IsHermitian) :
    ∀ᶠ M : ℕ in atTop, disorderedPhysicalTraceMesh bnd U K g V M≠0 := by
  have hPos : 0 < (exp (-(hamiltonian L bnd K g+spinEmbedExterior U V))).trace.re :=
    partitionFunction_pos _ hV
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (disorderedPhysicalTraceMesh_tendsto bnd U K g V)
  filter_upwards [ht.eventually_const_lt hPos] with M hM
  intro h
  dsimp only [Function.comp_apply] at hM
  rw [h,Complex.zero_re] at hM
  exact (lt_irrefl _) hM

theorem disorderedPhysical_common_conditional {M : ℕ}
    (bnd : Boundary) (U : Finset (Site L)) (P : Finset U)
    (K g : ℝ) (hg : 0≤g) (V : SpinCutMatrix (SpinOutside U))
    (F : (Fin (M+1)→SpinConfig P) → (Fin (M+1)→SpinConfig (SpinOutside P)) → ℂ) :
    let t := ((M:ℝ)+1)⁻¹
    let W := disorderedPhysicalCondWeight (M:=M) bnd U P K g t
    let C := disorderedPhysicalExteriorFactor (M:=M) bnd U P K g t V
    disorderedWorldlineAverage W C F =
      disorderedWorldlineAverage W C (fun _ b=>disorderedWorldlineCondition W F b) := by
  intro t W C
  exact disorderedWorldlineAverage_reproduces W C
    (disorderedPhysicalCondWeight_Q_pos bnd U P K g t hg (by dsimp [t]; positivity)) F

end TFIMCKG
