module
public import TFIMCKG.ExteriorExactProjection

/-! Exact information projection from a prescribed faithful exterior
density, with Pythagoras and Pinsker for singular extensions too. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set Filter
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators Kronecker Topology

variable {s i o n : Type*} [Fintype s] [DecidableEq s]
  [Fintype i] [DecidableEq i] [Nonempty i] [Fintype o] [DecidableEq o] [Nonempty o]
  [Fintype n] [DecidableEq n] [Nonempty n]

def exteriorProductReference (ν : FaithfulDensityMatrix o) : FaithfulDensityMatrix (i×o) where
  matrix := (Fintype.card i:ℝ)⁻¹ • ((1:Matrix i i ℂ)⊗ₖν.matrix)
  posDef := (Matrix.PosDef.one.kronecker ν.posDef).smul (by positivity)
  trace_one := by
    rw [Matrix.trace_smul,Matrix.trace_kronecker,Matrix.trace_one,ν.trace_one,mul_one,Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem exteriorProductReference_marginal (ν : FaithfulDensityMatrix o) :
    exteriorPartialTrace (exteriorProductReference (i:=i) ν).matrix=ν.matrix := by
  ext a b
  rw [exteriorPartialTrace_entries]
  change ∑k:i, ((Fintype.card i:ℝ)⁻¹ • ((1:Matrix i i ℂ) ⊗ₖ ν.matrix)) (k,a) (k,b)=_
  simp only [Matrix.smul_apply,Matrix.kronecker_apply,Matrix.one_apply_eq,one_mul,Complex.real_smul,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]

theorem exterior_matrixTraceNorm_continuous :
    Continuous (matrixTraceNorm : Matrix n n ℂ→ℝ) := by
  let F : Matrix n n ℂ →ₗ[ℂ] (Matrix n n ℂ →L[ℂ] ℂ) :=
    { toFun := fun B => ((Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulRight ℂ B)).toContinuousLinearMap
      map_add' := fun A B => by ext X;change (X*(A+B)).trace=(X*A).trace+(X*B).trace;rw [mul_add,Matrix.trace_add]
      map_smul' := fun c A => by ext X;change (X*(c • A)).trace=(c • ((X*A).trace));rw [Matrix.mul_smul,Matrix.trace_smul] }
  exact F.continuous_of_finiteDimensional.norm

theorem exterior_matrixTraceNorm_eq_zero {D : Matrix n n ℂ} (h : matrixTraceNorm D=0) : D=0 := by
  have H := norm_trace_mul_le_opNorm_mul_traceNorm Dᴴ D
  rw [h,mul_zero,trace_conjTranspose_mul_eq_gaussianHSNormSq] at H
  rw [Complex.norm_real,Real.norm_of_nonneg (gaussianHSNormSq_nonneg D)] at H
  exact (gaussianHSNormSq_eq_zero_iff D).mp (le_antisymm H (gaussianHSNormSq_nonneg D))

set_option maxHeartbeats 1200000 in
theorem exterior_closed_pinsker (A : Matrix n n ℂ) (hA : A.PosSemidef) (htr : A.trace=1)
    (σ : FaithfulDensityMatrix n) :
    matrixTraceNorm (A-σ.matrix)^2/2≤exteriorEntropyClosed A σ := by
  let g (u : ℝ) := matrixTraceNorm (exteriorAffineMix A σ.matrix u-σ.matrix)^2/2
  have hc : Continuous g := (exterior_matrixTraceNorm_continuous.comp
    ((exteriorAffineMix_continuous A σ.matrix).sub continuous_const)).pow 2 |>.div_const 2
  have hh0 : g 0=matrixTraceNorm (A-σ.matrix)^2/2 := by
    unfold g
    rw [exteriorAffineMix_zero]
  have hl : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (g 0)) :=
    (hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  rw [hh0] at hl
  apply le_of_tendsto_of_tendsto hl (exterior_entropyClosed_mix_tendsto hA σ)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with u hu hu₁
  let r := exteriorFaithfulApprox A hA htr σ (show 0<u from hu) hu₁.le
  change matrixTraceNorm (r.matrix-σ.matrix)^2/2≤exteriorEntropyClosed r.matrix σ
  rw [exterior_entropyClosed_faithful]
  exact umegakiEntropy_pinsker r σ

theorem exterior_entropyClosed_affine_tendsto {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (γ σ : FaithfulDensityMatrix n) :
    Tendsto (fun u : ℝ=>exteriorEntropyClosed (exteriorAffineMix A γ.matrix u) σ)
      (𝓝[>] (0:ℝ)) (𝓝 (exteriorEntropyClosed A σ)) := by
  have hC := exteriorAffineMix_cfc_cont hA.isHermitian γ.posDef.isHermitian _
    Real.continuous_mul_log
  let tr := Matrix.traceLinearMap n ℂ ℂ
  have hF : Continuous (fun u : ℝ=>exteriorEntropyClosed (exteriorAffineMix A γ.matrix u) σ) := by
    unfold exteriorEntropyClosed
    exact Complex.continuous_re.comp <| tr.continuous_of_finiteDimensional.comp <|
      hC.sub ((exteriorAffineMix_continuous A γ.matrix).mul continuous_const)
  simpa only [exteriorAffineMix_zero] using (hF.continuousAt (x:=0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

set_option maxHeartbeats 1200000 in
theorem exterior_information_projection_closed (B : Finset s) (ν : FaithfulDensityMatrix o)
    {Q : Matrix (SpinConfig B×o) (SpinConfig B×o) ℂ} (hQ : Q.IsHermitian) :
    ∃ V : Matrix o o ℂ,∃ hV : ((1:SpinCutMatrix B)⊗ₖV).IsHermitian,
      let γ := gibbsDensity (Q+((1:SpinCutMatrix B)⊗ₖV)) (hQ.add hV)
      let σ := gibbsDensity Q hQ
      exteriorPartialTrace γ.matrix=ν.matrix ∧
      ∀ τ : Matrix (SpinConfig B×o) (SpinConfig B×o) ℂ, τ.PosSemidef → τ.trace=1 →
        exteriorPartialTrace τ=ν.matrix →
        exteriorEntropyClosed τ σ-exteriorEntropyClosed γ.matrix σ=exteriorEntropyClosed τ γ ∧
        matrixTraceNorm (τ-γ.matrix)^2/2≤exteriorEntropyClosed τ σ-exteriorEntropyClosed γ.matrix σ ∧
        (exteriorEntropyClosed γ.matrix σ=exteriorEntropyClosed τ σ ↔ γ.matrix=τ) := by
  let r := exteriorProductReference (i:=SpinConfig B) ν
  obtain ⟨V,hV,hm,hproj⟩ := exterior_information_projection_faithful B r hQ
  let γ := gibbsDensity (Q+((1:SpinCutMatrix B)⊗ₖV)) (hQ.add hV)
  let σ := gibbsDensity Q hQ
  have hmγ : exteriorPartialTrace γ.matrix=ν.matrix := hm.trans (exteriorProductReference_marginal ν)
  refine ⟨V,hV,hmγ,?_⟩
  intro τ hτ htr hτν
  have hP : exteriorEntropyClosed τ σ-exteriorEntropyClosed γ.matrix σ=exteriorEntropyClosed τ γ := by
    apply tendsto_nhds_unique
      ((exterior_entropyClosed_affine_tendsto hτ γ σ).sub tendsto_const_nhds)
    apply (exterior_entropyClosed_mix_tendsto hτ γ).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with u hu hu₁
    let τu := exteriorFaithfulApprox τ hτ htr γ (show 0<u from hu) hu₁.le
    have hs : exteriorPartialTrace τu.matrix=exteriorPartialTrace r.matrix := by
      have hs₀ := exterior_same_marginal_mix γ.matrix τ γ.matrix (hτν.trans hmγ.symm) u
      have hself : exteriorAffineMix γ.matrix γ.matrix u=γ.matrix := by
        unfold exteriorAffineMix
        rw [←add_smul,sub_add_cancel,one_smul]
      rw [hself] at hs₀
      exact hs₀.trans hm
    change exteriorEntropyClosed τu.matrix γ =
      exteriorEntropyClosed τu.matrix σ-exteriorEntropyClosed γ.matrix σ
    rw [exterior_entropyClosed_faithful,exterior_entropyClosed_faithful,exterior_entropyClosed_faithful]
    exact (hproj τu hs).1.symm
  have hpin := (exterior_closed_pinsker τ hτ htr γ).trans_eq hP.symm
  refine ⟨hP,hpin,?_⟩
  constructor
  · intro h
    rw [←h,sub_self] at hpin
    have hzero : matrixTraceNorm (τ-γ.matrix)=0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [hpin]) (sq_nonneg _))
    exact (sub_eq_zero.mp (exterior_matrixTraceNorm_eq_zero hzero)).symm
  · rintro rfl
    rfl

end TFIMCKG
