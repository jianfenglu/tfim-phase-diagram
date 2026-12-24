module
public import TFIMCKG.DisorderedWorldlineVariation
/-! Convert the equal-mesh variation bound to a volume-independent and
perturbation-strength-independent eventual bound. The normalization is
the actual finite Gibbs partition trace and retains the exact limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Filter NormedSpace
open scoped BigOperators Classical Matrix Matrix.Norms.Operator Kronecker Topology

variable {L : ℕ}

theorem disorderedPhysicalMesh_normalized_variation (bnd : Boundary)
    (U : Finset (Site L)) (K g : ℝ) (hg : 0≤g) (V : SpinCutMatrix (SpinOutside U))
    (hD : (-(Matrix.blockDiagonal (disorderedMeshDiagonal bnd U K g V))).IsHermitian)
    (hV : (hamiltonian L bnd K g+spinEmbedExterior U V).IsHermitian)
    (hBound : ∀ M, disorderedPhysicalBlockMeanBound bnd U K g V M)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ M : ℕ in atTop,
      let t := ((M:ℝ)+1)⁻¹
      let D := disorderedMeshDiagonal bnd U K g V
      (∑ w : Fin (M+1)→SpinConfig U, ‖(disorderedMeshTransverseWeight
        (exp (t • disorderedMeshFlip U g)) w * disorderedMeshExteriorWeight
        (fun a=>exp (t • D a)) w) / disorderedPhysicalTraceMesh bnd U K g V M‖) ≤
        (1+ε)*Real.cosh g ^ U.card := by
  let H := hamiltonian L bnd K g+spinEmbedExterior U V
  let D := disorderedMeshDiagonal bnd U K g V
  let Φ := Matrix.blockDiagonal D
  let B := ((1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g)
  let Z := partitionFunction H
  let Z₀ := partitionFunction (-Φ)
  have hQ : (-(Φ+B)).IsHermitian := by
    change (-(Matrix.blockDiagonal (disorderedMeshDiagonal bnd U K g V) +
      ((1 : SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g))).IsHermitian
    rw [←disorderedMeshPhysical_exponent]
    rw [←map_neg,neg_neg]
    exact hV.reindex (disorderedMeshRegister U)
  have hZ : 0<Z := partitionFunction_pos H hV
  have hZ₀ : Z₀≤Z := by
    have hh := disordered_block_partition_le D (disorderedMeshFlip U g)
      (disordered_meshFlip_diag_zero g) hD hQ
    change Z₀≤partitionFunction (-(Φ+B)) at hh
    apply hh.trans_eq
    unfold partitionFunction gibbsWeight
    rw [neg_neg]
    change (exp (Matrix.blockDiagonal (disorderedMeshDiagonal bnd U K g V)+
      ((1:SpinCutMatrix (SpinOutside U)) ⊗ₖ disorderedMeshFlip U g))).trace.re = (exp (-H)).trace.re
    rw [←disorderedMeshPhysical_exponent,←exteriorRegisterReindex_exp,exteriorRegisterReindex_trace]
  have hL : Z/(1+ε)<Z := div_lt_self hZ (by linarith)
  have hLim := Complex.continuous_re.continuousAt.tendsto.comp
    (disorderedPhysicalTraceMesh_tendsto bnd U K g V)
  change Tendsto (fun M=>(disorderedPhysicalTraceMesh bnd U K g V M).re) atTop (𝓝 Z) at hLim
  filter_upwards [hLim.eventually_const_lt hL] with M hM
  let t := ((M:ℝ)+1)⁻¹
  let X := disorderedPhysicalTraceMesh bnd U K g V M
  have hP' : 0<Z/(1+ε) := div_pos hZ (by positivity)
  have hX : 0<‖X‖ := hP'.trans ((show Z/(1+ε)<X.re from hM).trans_le (Complex.re_le_norm X))
  have hX' : Z≤(1+ε)*‖X‖ := by
    have h := (div_le_iff₀ (by positivity : 0<1+ε)).mp
      (((show Z/(1+ε)<X.re from hM).le).trans (Complex.re_le_norm X))
    simpa only [mul_comm] using h
  let C := Real.cosh g ^ U.card
  have hC : 0≤C := pow_nonneg (Real.cosh_pos _).le _
  let F (w : Fin (M+1)→SpinConfig U) :=
    disorderedMeshTransverseWeight (exp (t • disorderedMeshFlip U g)) w *
      disorderedMeshExteriorWeight (fun a=>exp (t • D a)) w
  change (∑ w, ‖F w/X‖)≤(1+ε)*C
  simp_rw [norm_div,←Finset.sum_div]
  apply (div_le_iff₀ hX).mpr
  have hsum : (∑ w, ‖F w‖)≤C*Z₀ :=
    disorderedPhysicalMesh_abs_mass_le bnd U K g hg V M (hBound M)
  calc
    _ ≤ C*Z := hsum.trans (mul_le_mul_of_nonneg_left hZ₀ hC)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hX' hC).trans_eq (by ring)

end TFIMCKG
