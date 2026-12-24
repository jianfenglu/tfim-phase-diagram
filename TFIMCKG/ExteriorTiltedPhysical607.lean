module
public import TFIMCKG.ExteriorTiltedNonunitaryRestoration
public import TFIMCKG.ExteriorTiltedReinstatement
public import TFIMCKG.ExteriorCommonClockIterate
public import TFIMCKG.ExteriorPathFilterContinuity
public import TFIMCKG.ExteriorGibbsSourceDerivative
import all TFIMCKG.TransportHeatMatrix

/-! Physical reinstatement of the terms deleted in A (6.7).
The propagator and its exact Gibbs endpoint are constructed on the actual
Hamiltonian segment; only the needed exterior commutator suppliers and the
untilted transport residual (6.6) are hypotheses. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

theorem exterior_tilt_gibbs_vector_norm_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (Q : Matrix n n ℂ) (hQ : Q.IsHermitian) :
    ‖gaussianVectorizeEquiv n (gibbsSqrt Q hQ)‖=1 := by
  have h : ‖gaussianVectorizeEquiv n (gibbsSqrt Q hQ)‖^2=1 := by
    rw [gaussianVectorize_norm_sq,←Complex.ofReal_re (gaussianHSNormSq _),
      ←trace_conjTranspose_mul_eq_gaussianHSNormSq,(gibbsSqrt_posDef Q hQ).isHermitian.eq,
      gibbsSqrt_mul_self,gibbsState_trace,Complex.one_re]
  nlinarith [norm_nonneg (gaussianVectorizeEquiv n (gibbsSqrt Q hQ))]

def exteriorTiltReinstatementCost : ℝ :=
  Real.exp 1+(2*sechExpMoment 1)^2+1/2

theorem exterior_tilt_reinstatement_cost_nonneg : 0≤exteriorTiltReinstatementCost := by
  unfold exteriorTiltReinstatementCost
  positivity

theorem exterior_tilted_actual_607 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q₀ E X : SpinCutMatrix ι) (hQ₀ : Q₀.IsHermitian) (hE : E.IsHermitian)
    (D T : ExteriorLROp ι) (ε δ δ' M : ℝ)
    (hε : 0≤ε) (hε₁ : ε≤1) (hδ : 0≤δ) (hM : 0≤M)
    (hX : ‖X‖≤1) (hm : ‖E‖≤1/2)
    (hu : exteriorTiltReinstatementCost*‖E‖≤1/2)
    (hSegment : ∀v : ℝ,v∈Icc (0:ℝ) 1 →
      let hQv := hQ₀.add (hE.smul (show IsSelfAdjoint (v:ℂ) from Complex.conj_ofReal v))
      ‖exteriorTiltCLMComm D (exteriorNormalizedGibbsSource hQv E)‖≤‖E‖*δ)
    (hBase : ‖exteriorNormalizedGibbsSource hQ₀ X-T‖≤M)
    (hComm : ‖exteriorTiltCLMComm D (exteriorNormalizedGibbsSource (hQ₀.add hE) X-T)‖≤δ')
    (h606 : let Ω₀ := gaussianVectorizeEquiv _ (gibbsSqrt Q₀ hQ₀)
      ‖(exteriorNormalizedGibbsSource hQ₀ X-T) (D Ω₀)‖≤ε*‖D Ω₀‖+δ) :
    let Ω := gaussianVectorizeEquiv _ (gibbsSqrt (Q₀+E) (hQ₀.add hE))
    ‖D ((exteriorNormalizedGibbsSource (hQ₀.add hE) X-T) Ω)‖≤
      (2*ε+(2*M+1)*(exteriorTiltReinstatementCost*‖E‖))*‖D Ω‖+(2+M)*δ+δ' := by
  intro Ω
  let Q (v : ℝ) := Q₀+v • E
  have hQ (v : ℝ) : (Q v).IsHermitian := by
    change (Q₀+(v:ℂ) • E).IsHermitian
    exact hQ₀.add (hE.smul (show IsSelfAdjoint (v:ℂ) from Complex.conj_ofReal v))
  let S (v : ℝ) := exteriorNormalizedGibbsSource (hQ v) E
  let ψ (v : ℝ) := gaussianVectorizeEquiv _ (gibbsSqrt (Q v) (hQ v))
  have hDeriv (v : ℝ) : HasDerivAt Q E v := by
    simpa [Q] using (((hasDerivAt_id v).smul_const E).const_add Q₀)
  have hS : ContinuousOn S (Icc (0:ℝ) 1) :=
    exterior_source_continuous_on Q (fun _=>E) hQ
      (continuous_iff_continuousAt.mpr fun v=>(hDeriv v).continuousAt).continuousOn continuousOn_const
  obtain ⟨B,_,hB⟩ := exterior_tilt_nonunitary_restoration S D ψ ‖E‖ δ
    (norm_nonneg _) hδ hS (fun v _=>exterior_normalized_source_norm (hQ v) E)
    (fun v hv=>hSegment v hv)
    (fun v _=>(exterior_gibbs_vector_path_hasDerivAt Q hQ E v (hDeriv v)).hasDerivWithinAt)
  obtain ⟨_,hBψ,hBn,hBD⟩ := hB 1 (by norm_num)
  have he0 : Q 0=Q₀ := by simp [Q]
  have he1 : Q 1=Q₀+E := by simp [Q]
  have hp {A A' : SpinCutMatrix ι} (hA : A.IsHermitian) (hA' : A'.IsHermitian) (he : A=A') :
      gaussianVectorizeEquiv _ (gibbsSqrt A hA)=gaussianVectorizeEquiv _ (gibbsSqrt A' hA') := by
    subst A'
    rfl
  have hψ0 : ψ 0=gaussianVectorizeEquiv _ (gibbsSqrt Q₀ hQ₀) := hp (hQ 0) hQ₀ he0
  have hψ1 : ψ 1=Ω := hp (hQ 1) (hQ₀.add hE) he1
  let u := exteriorTiltReinstatementCost*‖E‖
  have hu₀ : 0≤u := mul_nonneg exterior_tilt_reinstatement_cost_nonneg (norm_nonneg _)
  have hsmall : ‖E‖*Real.exp (2*‖E‖)≤u := by
    change ‖E‖*Real.exp (2*‖E‖)≤exteriorTiltReinstatementCost*‖E‖
    rw [mul_comm ‖E‖]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (Real.exp_le_exp.mpr (show 2*‖E‖≤1 by linarith only [hm])).trans
    unfold exteriorTiltReinstatementCost
    nlinarith only [sq_nonneg (2*sechExpMoment 1)]
  have hBn' : ‖B 1-1‖≤u := by
    apply hBn.trans (_ : ‖E‖*Real.exp ‖E‖≤u)
    apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (norm_nonneg _)).trans hsmall
    linarith [norm_nonneg E]
  have hBD' : ‖exteriorTiltCLMComm D (B 1)‖≤u*δ :=
    hBD.trans (mul_le_mul_of_nonneg_right hsmall hδ)
  let A := exteriorNormalizedGibbsSource (hQ₀.add hE) X-T
  let A₀ := exteriorNormalizedGibbsSource hQ₀ X-T
  have hA : ‖A-A₀‖≤u := by
    dsimp only [A,A₀]
    rw [sub_sub_sub_cancel_right]
    apply (exterior_tilt_normalized_source_lipschitz hQ₀ (hQ₀.add hE) X).trans
    rw [add_sub_cancel_left]
    apply (mul_le_of_le_one_right (by positivity) hX).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold exteriorTiltReinstatementCost
    linarith only [Real.exp_pos 1]
  have hp0 : ‖ψ 0‖≤1 := (exterior_tilt_gibbs_vector_norm_one _ _).le
  have hp1 : ‖B 1 (ψ 0)‖≤1 := by
    rw [hBψ]
    exact (exterior_tilt_gibbs_vector_norm_one _ _).le
  have hres := exterior_tilt_reinstate_direct D (B 1) A A₀ (ψ 0) u ε δ δ' M
    hu₀ hu hε hδ hM hp0 hp1 hBn' hBD' hA hBase hComm (by simpa only [hψ0] using h606)
  dsimp only at hres
  rw [hBψ,hψ1] at hres
  apply hres.trans
  have hx₀ : 0≤ε+M*u := by positivity
  have hmu : M*u≤M/2 := by nlinarith only [mul_le_mul_of_nonneg_left hu hM]
  have h' : (2*(ε+M*u)*u+1+M*u)*δ≤(2+M)*δ := by
    apply mul_le_mul_of_nonneg_right _ hδ
    have := mul_le_mul_of_nonneg_left (show 2*u≤1 by linarith only [hu]) hx₀
    nlinarith only [this,hε₁,hmu]
  calc
    _ ≤ (2*(ε+M*u)+u)*‖D Ω‖+(2+M)*δ+δ' :=
      add_le_add (add_le_add le_rfl h') le_rfl
    _ = _ := by ring

end TFIMCKG
