module
public import TFIMCKG.ExteriorTiltedVectorApprox
public import TFIMCKG.ExteriorClockExponentialBudget

/-! From the manuscript's modular mismatch to stationarity of local
real-time expectation on low-parent-energy states, including all PSD states. -/
@[expose] public noncomputable section
namespace TFIMCKG
open Set Filter MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exterior_modular_time_trace (r : FaithfulDensityMatrix n) (X : Matrix n n ℂ) (t : ℝ) :
    (heisenbergTime (matrixLog r.matrix r.posDef) X t*r.matrix).trace =(X*r.matrix).trace := by
  let U := CFC.sqrt r.matrix
  let D := matrixLog r.matrix r.posDef
  let a := Complex.I*(t:ℂ)
  let b := -Complex.I*(t:ℂ)
  let L := NormedSpace.exp (a • D)
  let R := NormedSpace.exp (b • D)
  have hU : U*U=r.matrix := CFC.sqrt_mul_sqrt_self _ r.posDef.posSemidef.nonneg
  have hR : Commute R r.matrix := by
    rw [←hU]
    have ht : Commute R U := (exterior_state_modular_commutes_sqrt r b).symm
    exact ht.mul_right ht
  have hRL : R*L=1 := by
    unfold R L
    rw [←exterior_exp_smul_add]
    have h : b+a=0 := by unfold a b; ring
    rw [h,zero_smul,NormedSpace.exp_zero]
  change (L*X*R*r.matrix).trace=(X*r.matrix).trace
  calc
    _ = ((L*X)*(R*r.matrix)).trace := by rw [mul_assoc]
    _ = ((R*r.matrix)*(L*X)).trace := Matrix.trace_mul_comm _ _
    _ = (r.matrix*X).trace := by
      rw [hR.eq,←mul_assoc (r.matrix*R),mul_assoc r.matrix R L,hRL,mul_one]
    _ = _ := Matrix.trace_mul_comm _ _

theorem exterior_trace_le_sqrt_test (r : FaithfulDensityMatrix n) (X : Matrix n n ℂ) :
    |(X*r.matrix).trace.re|≤cutHSNorm (X*CFC.sqrt r.matrix) := by
  let Y := CFC.sqrt r.matrix
  have hY : Y.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg r.matrix)).isHermitian
  have hy : Y*Y=r.matrix := CFC.sqrt_mul_sqrt_self _ r.posDef.posSemidef.nonneg
  have hpair : inner ℂ (gaussianVectorizeEquiv n Y) (gaussianVectorizeEquiv n (X*Y)) =
      (X*r.matrix).trace := by
    rw [gaussianVectorize_inner,gaussianHSPairing,hY.eq,Matrix.trace_mul_comm Y,mul_assoc,hy]
  apply (Complex.abs_re_le_norm _).trans
  rw [←hpair]
  have hh := norm_inner_le_norm (𝕜:=ℂ) (gaussianVectorizeEquiv n Y) (gaussianVectorizeEquiv n (X*Y))
  rw [exterior_gaussianVec_norm_eq_HS,exterior_gaussianVec_norm_eq_HS,
    show cutHSNorm Y=1 from exterior_faithful_sqrt_hs r,one_mul] at hh
  exact hh

theorem exterior_trace_le_modular_mismatch (Q X : Matrix n n ℂ)
    (r : FaithfulDensityMatrix n) (t : ℝ) :
    |((heisenbergTime Q X t-X)*r.matrix).trace.re| ≤
      cutHSNorm (exteriorMismatchLinear Q r t X) := by
  let D := matrixLog r.matrix r.posDef
  have h := exterior_trace_le_sqrt_test r (heisenbergTime Q X t-heisenbergTime D X (-t))
  simp only [sub_mul,Matrix.trace_sub] at h ⊢
  have hv : (heisenbergTime D X (-t)*r.matrix).trace=(X*r.matrix).trace :=
    exterior_modular_time_trace r X (-t)
  rw [hv] at h
  change _ ≤ cutHSNorm ((heisenbergTime Q X t-heisenbergTime D X (-t))*CFC.sqrt r.matrix)
  rw [sub_mul]
  exact h

set_option maxHeartbeats 900000 in
theorem exterior_tfim_modular_clock_trace_faithful (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g t : ℝ)
    (r : FaithfulDensityMatrix (SpinConfig (Site L))) (X : SpinCutMatrix (Site L))
    (hX : X∈spinCutAlgebra (B:Set _)) (hXn : ‖X‖≤1)
    {ζ : ℝ} (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    let Q := hamiltonian L b K g
    let p := exteriorTFIMRegionalProposal L B
    |((heisenbergTime Q X t-X)*r.matrix).trace.re|≤
      ζ+Real.exp (exteriorClockLocalExponent K g*(exteriorClockSize B.card ζ)^2+2*Real.pi*|t|)*
        Real.sqrt (gaussianParentForm Q p (CFC.sqrt r.matrix)) := by
  intro Q p
  apply (exterior_trace_le_modular_mismatch Q X r t).trans
  exact exterior_tfim_local_modular_mismatch L B b K g t r X hX hXn hζ hζ₁

theorem exterior_tfim_modular_clock_trace_all_states (L : ℕ) (B : Finset (Site L)) (b : Boundary) (K g t : ℝ)
    (ρ X : SpinCutMatrix (Site L)) (hρ : ρ.PosSemidef) (hρt : ρ.trace=1)
    (hX : X∈spinCutAlgebra (B:Set _)) (hXn : ‖X‖≤1)
    {ζ : ℝ} (hζ : 0<ζ) (hζ₁ : ζ≤1) :
    let Q := hamiltonian L b K g
    let p := exteriorTFIMRegionalProposal L B
    |((heisenbergTime Q X t-X)*ρ).trace.re|≤
      ζ+Real.exp (exteriorClockLocalExponent K g*(exteriorClockSize B.card ζ)^2+2*Real.pi*|t|)*
        Real.sqrt (gaussianParentForm Q p (CFC.sqrt ρ)) := by
  intro Q p
  let hQ := hamiltonian_isHermitian L b K g
  let σ := gibbsDensity Q hQ
  let T := heisenbergTime Q X t-X
  let M := Real.exp (exteriorClockLocalExponent K g*(exteriorClockSize B.card ζ)^2+2*Real.pi*|t|)
  let F (R : SpinCutMatrix (Site L)) := |(T*R).trace.re|
  have hF : Continuous F := by
    let tr := Matrix.traceLinearMap (SpinConfig (Site L)) ℂ ℂ
    exact continuous_abs.comp (Complex.continuous_re.comp
      (tr.continuous_of_finiteDimensional.comp (continuous_const.mul continuous_id)))
  have hm : Tendsto (fun u : ℝ=>exteriorAffineMix ρ σ.matrix u) (𝓝[>] (0:ℝ)) (𝓝 ρ) := by
    simpa only [exteriorAffineMix_zero] using
      ((exteriorAffineMix_continuous ρ σ.matrix).continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hL := hF.continuousAt.tendsto.comp hm
  have hp (i : B×Fin 3) : (p i).IsHermitian := pauliProposals_isHermitian L _
  have he := (exterior_parentEnergy_continuous hQ p hp).continuousAt.tendsto.comp (exterior_sqrt_mix_tendsto hρ σ)
  let f (v : ℝ) := ζ+M*Real.sqrt v
  have hf : Continuous f := by unfold f; fun_prop
  have hR := hf.continuousAt.tendsto.comp he
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with u hu hu₁
  exact exterior_tfim_modular_clock_trace_faithful L B b K g t
    (exteriorFaithfulApprox ρ hρ hρt σ (show 0<u from hu) hu₁.le) X hX hXn hζ hζ₁

end TFIMCKG
