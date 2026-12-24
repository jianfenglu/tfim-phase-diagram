module
public import TFIMCKG.ExteriorClosedProjection

/-! Corollary 4.7(i), in its equivalent local test-observable form.
The LPPL hypothesis appears only on actual tilted Gibbs states. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set Filter
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker Topology

variable {i o : Type*} [Fintype i] [DecidableEq i] [Nonempty i] [Fintype o] [DecidableEq o] [Nonempty o]

def exteriorTiltTestEnvelope (Q : Matrix (i×o) (i×o) ℂ) (hQ : Q.IsHermitian)
    (O : Matrix (i×o) (i×o) ℂ) (f : ℝ) : Prop :=
  ∀ V : Matrix o o ℂ, ∀ hV : ((1:Matrix i i ℂ)⊗ₖV).IsHermitian,
    |(((gibbsDensity (Q+((1:Matrix i i ℂ)⊗ₖV)) (hQ.add hV)).matrix -
      (gibbsDensity Q hQ).matrix)*O).trace.re|≤f

theorem exterior_tfim_local_test_faithful
    (L : ℕ) (B : Finset (Site L)) (bnd : Boundary) (K g : ℝ)
    (ρ : FaithfulDensityMatrix (SpinConfig B × SpinConfig (SpinOutside B)))
    (O : Matrix (SpinConfig B × SpinConfig (SpinOutside B)) (SpinConfig B × SpinConfig (SpinOutside B)) ℂ)
    (hO : ‖O‖≤1) (f : ℝ) {η : ℝ} (hη : 0<η) (hη₁ : η≤1) :
    let e := spinRegisterSplit B
    let Q := exteriorRegisterReindex e (hamiltonian L bnd K g)
    let hQ : Q.IsHermitian := physicalEmbedding_hermitian
      (exteriorRegisterReindex e).toStarAlgHom (hamiltonian_isHermitian L bnd K g)
    let p (j : B×Fin 3) := exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)
    exteriorTiltTestEnvelope Q hQ O f →
    |((ρ.matrix-(gibbsDensity Q hQ).matrix)*O).trace.re| ≤
      f+Real.sqrt (2*(η+Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)*
        Real.sqrt (gaussianParentForm Q p (CFC.sqrt ρ.matrix)))) := by
  intro e Q hQ p hTilt
  let ν : FaithfulDensityMatrix (SpinConfig (SpinOutside B)) :=
    ⟨exteriorPartialTrace ρ.matrix,exteriorPartialTrace_posDef ρ.posDef,
      (exteriorPartialTrace_trace ρ.matrix).trans ρ.trace_one⟩
  obtain ⟨V,hV,hm,hproj⟩ := exterior_information_projection_closed (o:=SpinConfig (SpinOutside B)) B ν hQ
  let γ := gibbsDensity (Q+((1:SpinCutMatrix B)⊗ₖV)) (hQ.add hV)
  let σ := gibbsDensity Q hQ
  have hpin := (hproj ρ.matrix ρ.posDef.posSemidef ρ.trace_one rfl).2.1
  rw [exterior_entropyClosed_faithful,exterior_entropyClosed_faithful] at hpin
  have h41 := exterior_tfim_variational_tuned_faithful L B bnd K g ρ γ hm hη hη₁
  have h1 := hpin.trans h41
  have h2 : matrixTraceNorm (ρ.matrix-γ.matrix) ≤
      Real.sqrt (2*(η+Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)*
        Real.sqrt (gaussianParentForm Q p (CFC.sqrt ρ.matrix)))) :=
    Real.le_sqrt_of_sq_le (by linarith only [h1])
  have h3 : |((ρ.matrix-γ.matrix)*O).trace.re|≤matrixTraceNorm (ρ.matrix-γ.matrix) := by
    apply (Complex.abs_re_le_norm _).trans
    rw [Matrix.trace_mul_comm]
    have h := norm_trace_mul_le_opNorm_mul_traceNorm O (ρ.matrix-γ.matrix)
    exact h.trans (mul_le_of_le_one_left (by unfold matrixTraceNorm;positivity) hO)
  have h4 := hTilt V hV
  have he : ((ρ.matrix-σ.matrix)*O).trace.re =
      ((ρ.matrix-γ.matrix)*O).trace.re+((γ.matrix-σ.matrix)*O).trace.re := by
    simp only [sub_mul,Matrix.trace_sub,Complex.sub_re]
    ring
  change |((ρ.matrix-σ.matrix)*O).trace.re|≤_
  rw [he,add_comm f]
  exact (abs_add_le _ _).trans (add_le_add (h3.trans h2) h4)

theorem exterior_tfim_local_test_all_states
    (L : ℕ) (B : Finset (Site L)) (bnd : Boundary) (K g : ℝ)
    (ρ O : Matrix (SpinConfig B × SpinConfig (SpinOutside B)) (SpinConfig B × SpinConfig (SpinOutside B)) ℂ)
    (hρ : ρ.PosSemidef) (hρt : ρ.trace=1) (hO : ‖O‖≤1) (f : ℝ) {η : ℝ}
    (hη : 0<η) (hη₁ : η≤1) :
    let e := spinRegisterSplit B
    let Q := exteriorRegisterReindex e (hamiltonian L bnd K g)
    let hQ : Q.IsHermitian := physicalEmbedding_hermitian
      (exteriorRegisterReindex e).toStarAlgHom (hamiltonian_isHermitian L bnd K g)
    let p (j : B×Fin 3) := exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)
    exteriorTiltTestEnvelope Q hQ O f →
    |((ρ-(gibbsDensity Q hQ).matrix)*O).trace.re| ≤
      f+Real.sqrt (2*(η+Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)*
        Real.sqrt (gaussianParentForm Q p (CFC.sqrt ρ)))) := by
  intro e Q hQ p hTilt
  let σ := gibbsDensity Q hQ
  let C := Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)
  let F (x : ℝ) := |((exteriorAffineMix ρ σ.matrix x-σ.matrix)*O).trace.re|
  have hF : Continuous F := by
    let tr := Matrix.traceLinearMap (SpinConfig B×SpinConfig (SpinOutside B)) ℂ ℂ
    exact continuous_abs.comp (Complex.continuous_re.comp
      (tr.continuous_of_finiteDimensional.comp
        (((exteriorAffineMix_continuous ρ σ.matrix).sub continuous_const).mul continuous_const)))
  have hF0 : F 0 = |((ρ-σ.matrix)*O).trace.re| := by unfold F; rw [exteriorAffineMix_zero]
  have hFl : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)) :=
    (hF.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  rw [hF0] at hFl
  have hp (j : B×Fin 3) : (p j).IsHermitian :=
    physicalEmbedding_hermitian (exteriorRegisterReindex e).toStarAlgHom (pauliProposals_isHermitian L _)
  have hG := (exterior_parentEnergy_continuous hQ p hp).continuousAt.tendsto.comp (exterior_sqrt_mix_tendsto hρ σ)
  let Z (Y : Matrix (SpinConfig B×SpinConfig (SpinOutside B)) (SpinConfig B×SpinConfig (SpinOutside B)) ℂ) : ℝ :=
    f+Real.sqrt (2*(η+C*Real.sqrt (gaussianParentForm Q p (CFC.sqrt Y))))
  have hlimit : Tendsto (fun x => Z (exteriorAffineMix ρ σ.matrix x))
      (𝓝[>] (0:ℝ)) (𝓝 (Z ρ)) :=
    tendsto_const_nhds.add (Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp hG)))))
  apply le_of_tendsto_of_tendsto hFl hlimit
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx hx₁
  exact exterior_tfim_local_test_faithful L B bnd K g
    (exteriorFaithfulApprox ρ hρ hρt σ (show 0<x from hx) hx₁.le) O hO f hη hη₁ hTilt

end TFIMCKG
