module
public import TFIMCKG.ExteriorPowersStormer
public import TFIMCKG.ExteriorLocalEquilibrium

/-! The normalized-state input to Lemma 4.9. An arbitrary contraction
on Hilbert–Schmidt space is tested only on actual exterior tilted Gibbs
vectors. The extension to a singular state is a norm limit. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set Filter
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators Kronecker Topology

variable {i o n : Type*} [Fintype i] [DecidableEq i] [Nonempty i]
  [Fintype o] [DecidableEq o] [Nonempty o] [Fintype n] [DecidableEq n]

def exteriorTiltVectorEnvelope {Q : Matrix (i×o) (i×o) ℂ} (hQ : Q.IsHermitian)
    (A : EuclideanSpace ℂ ((i×o)×(i×o)) →L[ℂ] EuclideanSpace ℂ ((i×o)×(i×o))) (a : ℝ) : Prop :=
  ∀ V : Matrix o o ℂ, ∀ hV : ((1:Matrix i i ℂ)⊗ₖV).IsHermitian,
    ‖A (gaussianVectorizeEquiv (i×o)
      (CFC.sqrt (gibbsDensity (Q+((1:Matrix i i ℂ)⊗ₖV)) (hQ.add hV)).matrix))‖≤a

theorem exterior_gaussianVec_norm_eq_HS (X : Matrix n n ℂ) :
    ‖gaussianVectorizeEquiv n X‖=cutHSNorm X := by
  have h : ‖gaussianVectorizeEquiv n X‖^2=cutHSNorm X^2 := by
    rw [gaussianVectorize_norm_sq,cutHSNorm_sq]
  have hp : 0≤‖gaussianVectorizeEquiv n X‖ := norm_nonneg _
  have hc : 0≤cutHSNorm X := cutHSNorm_nonneg _
  exact (Real.sqrt_sq hp).symm.trans ((congrArg Real.sqrt h).trans (Real.sqrt_sq hc))

theorem exterior_tfim_tilt_vector_faithful
    (L : ℕ) (B : Finset (Site L)) (bnd : Boundary) (K g : ℝ)
    (ρ : FaithfulDensityMatrix (SpinConfig B × SpinConfig (SpinOutside B)))
    (A : EuclideanSpace ℂ ((SpinConfig B × SpinConfig (SpinOutside B))×(SpinConfig B × SpinConfig (SpinOutside B)))
      →L[ℂ] EuclideanSpace ℂ ((SpinConfig B × SpinConfig (SpinOutside B))×(SpinConfig B × SpinConfig (SpinOutside B))))
    (hA : ‖A‖≤1) (a η : ℝ) (hη : 0<η) (hη₁ : η≤1) :
    let e := spinRegisterSplit B
    let Q := exteriorRegisterReindex e (hamiltonian L bnd K g)
    let hQ : Q.IsHermitian := physicalEmbedding_hermitian
      (exteriorRegisterReindex e).toStarAlgHom (hamiltonian_isHermitian L bnd K g)
    let p (j : B×Fin 3) := exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)
    let C := Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)
    exteriorTiltVectorEnvelope hQ A a →
    ‖A (gaussianVectorizeEquiv _ (CFC.sqrt ρ.matrix))‖ ≤
      a+Real.sqrt (Real.sqrt (2*(η+C*Real.sqrt (gaussianParentForm Q p (CFC.sqrt ρ.matrix))))) := by
  intro e Q hQ p C hTilt
  let ν : FaithfulDensityMatrix (SpinConfig (SpinOutside B)) :=
    ⟨exteriorPartialTrace ρ.matrix,exteriorPartialTrace_posDef ρ.posDef,
      (exteriorPartialTrace_trace ρ.matrix).trans ρ.trace_one⟩
  obtain ⟨V,hV,hm,hproj⟩ := exterior_information_projection_closed (o:=SpinConfig (SpinOutside B)) B ν hQ
  let γ := gibbsDensity (Q+((1:SpinCutMatrix B)⊗ₖV)) (hQ.add hV)
  let r := CFC.sqrt ρ.matrix
  let s := CFC.sqrt γ.matrix
  let M := 2*(η+C*Real.sqrt (gaussianParentForm Q p r))
  have hpin := (hproj ρ.matrix ρ.posDef.posSemidef ρ.trace_one rfl).2.1
  rw [exterior_entropyClosed_faithful,exterior_entropyClosed_faithful] at hpin
  have h41 := exterior_tfim_variational_tuned_faithful L B bnd K g ρ γ hm hη hη₁
  have hn : matrixTraceNorm (ρ.matrix-γ.matrix) ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le (by unfold M C r; linarith only [hpin.trans h41])
  have hs : cutHSNorm (r-s)≤Real.sqrt (Real.sqrt M) :=
    Real.le_sqrt_of_sq_le ((exterior_powers_stormer ρ.posDef.posSemidef γ.posDef.posSemidef).trans hn)
  have he : A (gaussianVectorizeEquiv _ r)=
      A (gaussianVectorizeEquiv _ (r-s))+A (gaussianVectorizeEquiv _ s) := by
    rw [←map_add,←map_add,sub_add_cancel]
  have hh : ‖A (gaussianVectorizeEquiv _ (r-s))‖≤cutHSNorm (r-s) := by
    apply (A.le_opNorm _).trans
    rw [exterior_gaussianVec_norm_eq_HS]
    exact mul_le_of_le_one_left (cutHSNorm_nonneg _) hA
  change ‖A (gaussianVectorizeEquiv _ r)‖≤a+Real.sqrt (Real.sqrt M)
  rw [he,add_comm a]
  exact (norm_add_le _ _).trans (add_le_add (hh.trans hs) (hTilt V hV))

theorem exterior_tfim_tilt_vector_all_states
    (L : ℕ) (B : Finset (Site L)) (bnd : Boundary) (K g : ℝ)
    (ρ : Matrix (SpinConfig B × SpinConfig (SpinOutside B)) (SpinConfig B × SpinConfig (SpinOutside B)) ℂ)
    (hρ : ρ.PosSemidef) (hρt : ρ.trace=1)
    (A : EuclideanSpace ℂ ((SpinConfig B × SpinConfig (SpinOutside B))×(SpinConfig B × SpinConfig (SpinOutside B)))
      →L[ℂ] EuclideanSpace ℂ ((SpinConfig B × SpinConfig (SpinOutside B))×(SpinConfig B × SpinConfig (SpinOutside B))))
    (hA : ‖A‖≤1) (a η : ℝ) (hη : 0<η) (hη₁ : η≤1) :
    let e := spinRegisterSplit B
    let Q := exteriorRegisterReindex e (hamiltonian L bnd K g)
    let hQ : Q.IsHermitian := physicalEmbedding_hermitian
      (exteriorRegisterReindex e).toStarAlgHom (hamiltonian_isHermitian L bnd K g)
    let p (j : B×Fin 3) := exteriorRegisterReindex e (exteriorTFIMRegionalProposal L B j)
    let C := Real.exp (exteriorVarFinalConstant K g*(exteriorClockSize B.card η)^2)
    exteriorTiltVectorEnvelope hQ A a →
    ‖A (gaussianVectorizeEquiv _ (CFC.sqrt ρ))‖ ≤
      a+Real.sqrt (Real.sqrt (2*(η+C*Real.sqrt (gaussianParentForm Q p (CFC.sqrt ρ))))) := by
  intro e Q hQ p C hTilt
  let σ := gibbsDensity Q hQ
  let T := A.comp ((gaussianVectorizeEquiv (SpinConfig B × SpinConfig (SpinOutside B))).toContinuousLinearEquiv.toContinuousLinearMap)
  have hs := exterior_sqrt_mix_tendsto hρ σ
  have hL := (T.continuous.norm.continuousAt (x:=CFC.sqrt ρ)).tendsto.comp hs
  have hp (j : B×Fin 3) : (p j).IsHermitian :=
    physicalEmbedding_hermitian (exteriorRegisterReindex e).toStarAlgHom (pauliProposals_isHermitian L _)
  have hE := (exterior_parentEnergy_continuous hQ p hp).continuousAt.tendsto.comp hs
  let F (v : ℝ) := a+Real.sqrt (Real.sqrt (2*(η+C*Real.sqrt v)))
  have hcF : Continuous F := by unfold F; fun_prop
  have hR := hcF.continuousAt.tendsto.comp hE
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with u hu hu₁
  exact exterior_tfim_tilt_vector_faithful L B bnd K g
    (exteriorFaithfulApprox ρ hρ hρt σ (show 0<u from hu) hu₁.le) A hA a η hη hη₁ hTilt

end TFIMCKG
