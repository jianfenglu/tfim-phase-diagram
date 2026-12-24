module
public import TFIMCKG.ExteriorFaithfulVariational
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Faithful approximation of both states with the same Gibbs state
preserves their exterior marginal exactly. Continuous functional
calculus removes the regularization even for singular states. -/
@[expose] public noncomputable section
namespace TFIMCKG
open MeasureTheory Set Filter
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker BigOperators Topology

variable {n i o ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype i] [DecidableEq i] [Nonempty i] [Fintype o] [DecidableEq o] [Nonempty o] [Fintype ι]

def exteriorAffineMix (A B : Matrix n n ℂ) (ε : ℝ) : Matrix n n ℂ :=
  (1-ε) • A+ε • B

def exteriorEntropyClosed (A : Matrix n n ℂ) (σ : FaithfulDensityMatrix n) : ℝ :=
  (cfc (fun x : ℝ=>x*Real.log x) A - A*matrixLog σ.matrix σ.posDef).trace.re

theorem exterior_entropyClosed_faithful (r σ : FaithfulDensityMatrix n) :
    exteriorEntropyClosed r.matrix σ=umegakiEntropy r σ := by
  have hlog : ContinuousOn Real.log (spectrum ℝ r.matrix) := by
    rw [r.posDef.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  unfold exteriorEntropyClosed umegakiEntropy matrixLog
  rw [cfc_mul (fun x : ℝ=>x) _ _ continuous_id.continuousOn hlog]
  rw [show cfc (fun x : ℝ=>x) r.matrix=r.matrix from cfc_id ℝ _ r.posDef.isHermitian, mul_sub]

theorem exteriorAffineMix_hermitian {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ε : ℝ) : (exteriorAffineMix A B ε).IsHermitian := by
  unfold exteriorAffineMix
  exact (hA.smul (by rfl : IsSelfAdjoint (1-ε))).add (hB.smul (by rfl : IsSelfAdjoint ε))

theorem exteriorAffineMix_continuous (A B : Matrix n n ℂ) : Continuous (exteriorAffineMix A B) := by
  unfold exteriorAffineMix
  fun_prop

@[simp] theorem exteriorAffineMix_zero (A B : Matrix n n ℂ) : exteriorAffineMix A B 0=A := by
  simp [exteriorAffineMix]

theorem exteriorAffineMix_psd {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {ε : ℝ} (hε : 0≤ε) (hε₁ : ε≤1) : (exteriorAffineMix A B ε).PosSemidef := by
  exact (hA.smul (sub_nonneg.mpr hε₁)).add (hB.smul hε)

def exteriorFaithfulApprox (A : Matrix n n ℂ) (hA : A.PosSemidef) (htr : A.trace=1)
    (σ : FaithfulDensityMatrix n) {ε : ℝ} (hε : 0<ε) (hε₁ : ε≤1) : FaithfulDensityMatrix n where
  matrix := exteriorAffineMix A σ.matrix ε
  posDef := Matrix.PosDef.posSemidef_add (hA.smul (sub_nonneg.mpr hε₁)) (σ.posDef.smul hε)
  trace_one := by
    unfold exteriorAffineMix
    rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,htr,σ.trace_one,
      ←add_smul,sub_add_cancel,one_smul]

theorem exteriorAffineMix_cfc_cont {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ→ℝ) (hf : Continuous f) : Continuous (fun u : ℝ=>cfc f (exteriorAffineMix A B u)) :=
  Continuous.cfc_of_mem_nhdsSet f (s:=univ) univ_mem (exteriorAffineMix_continuous A B)
    (exteriorAffineMix_hermitian hA hB) hf.continuousOn

theorem exterior_entropyClosed_mix_tendsto {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (σ : FaithfulDensityMatrix n) :
    Tendsto (fun u : ℝ=>exteriorEntropyClosed (exteriorAffineMix A σ.matrix u) σ)
      (𝓝[>] (0:ℝ)) (𝓝 (exteriorEntropyClosed A σ)) := by
  have hC := exteriorAffineMix_cfc_cont hA.isHermitian σ.posDef.isHermitian _
    Real.continuous_mul_log
  let tr := Matrix.traceLinearMap n ℂ ℂ
  have hF : Continuous (fun u : ℝ=>exteriorEntropyClosed (exteriorAffineMix A σ.matrix u) σ) := by
    unfold exteriorEntropyClosed
    exact Complex.continuous_re.comp <| tr.continuous_of_finiteDimensional.comp <|
      hC.sub ((exteriorAffineMix_continuous A σ.matrix).mul continuous_const)
  simpa only [exteriorAffineMix_zero] using (hF.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem exterior_sqrt_mix_tendsto {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (σ : FaithfulDensityMatrix n) :
    Tendsto (fun u : ℝ=>CFC.sqrt (exteriorAffineMix A σ.matrix u))
      (𝓝[>] (0:ℝ)) (𝓝 (CFC.sqrt A)) := by
  have hC := exteriorAffineMix_cfc_cont hA.isHermitian σ.posDef.isHermitian _
    Real.continuous_sqrt
  have hC' : Tendsto (fun u : ℝ=>cfc Real.sqrt (exteriorAffineMix A σ.matrix u))
      (𝓝[>] (0:ℝ)) (𝓝 (cfc Real.sqrt A)) := by
    simpa only [exteriorAffineMix_zero] using (hC.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hEq (X : Matrix n n ℂ) (hX : 0≤X) : CFC.sqrt X=cfc Real.sqrt X := by
    rw [CFC.sqrt_eq_real_sqrt _ hX,cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero]
  rw [←hEq A hA.nonneg] at hC' 
  apply hC'.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with u hu hu₁
  exact (hEq _ (exteriorAffineMix_psd hA σ.posDef.posSemidef hu.le hu₁.le).nonneg).symm

theorem exterior_parentEnergy_continuous [Nonempty n] {Q : Matrix n n ℂ} (hQ : Q.IsHermitian)
    (p : ι→Matrix n n ℂ) (hp : ∀j,(p j).IsHermitian) :
    Continuous (gaussianParentForm Q p) := by
  change Continuous (fun Y => gaussianParentForm Q p Y)
  simp_rw [gaussianParentForm_eq_neg_doubledGenerator hQ p hp]
  have hG : Continuous (gaussianDoubledGenerator hQ p) :=
    (gaussianDoubledGenerator hQ p).continuous_of_finiteDimensional
  let tr := Matrix.traceLinearMap n ℂ ℂ
  exact Complex.continuous_re.comp <| tr.continuous_of_finiteDimensional.comp <|
    continuous_star.mul hG.neg

theorem exterior_same_marginal_mix (A B Sg : Matrix (i×o) (i×o) ℂ)
    (hAB : exteriorPartialTrace B=exteriorPartialTrace A) (u : ℝ) :
    exteriorPartialTrace (exteriorAffineMix B Sg u)=exteriorPartialTrace (exteriorAffineMix A Sg u) := by
  ext a b
  rw [exteriorPartialTrace_entries,exteriorPartialTrace_entries]
  simp only [exteriorAffineMix,Matrix.add_apply,Matrix.smul_apply,Finset.sum_add_distrib,←Finset.smul_sum,
    ←exteriorPartialTrace_entries,hAB]

theorem exterior_singular_variational_extension {Q : Matrix (i×o) (i×o) ℂ}
    (hQ : Q.IsHermitian) (p : ι→Matrix (i×o) (i×o) ℂ) (hp : ∀j,(p j).IsHermitian)
    (σ : FaithfulDensityMatrix (i×o)) (η C : ℝ)
    (h : ∀ r s : FaithfulDensityMatrix (i×o), exteriorPartialTrace s.matrix=exteriorPartialTrace r.matrix →
      umegakiEntropy r σ-umegakiEntropy s σ≤η+C*Real.sqrt (gaussianParentForm Q p (CFC.sqrt r.matrix)))
    (A B : Matrix (i×o) (i×o) ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAtr : A.trace=1) (hBtr : B.trace=1) (hm : exteriorPartialTrace B=exteriorPartialTrace A) :
    exteriorEntropyClosed A σ-exteriorEntropyClosed B σ≤η+C*Real.sqrt (gaussianParentForm Q p (CFC.sqrt A)) := by
  have hC : Tendsto
      (fun u : ℝ=>η+C*Real.sqrt (gaussianParentForm Q p (CFC.sqrt (exteriorAffineMix A σ.matrix u))))
      (𝓝[>] (0:ℝ)) (𝓝 (η+C*Real.sqrt (gaussianParentForm Q p (CFC.sqrt A)))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        ((exterior_parentEnergy_continuous hQ p hp).continuousAt.tendsto.comp (exterior_sqrt_mix_tendsto hA σ))))
  have hL := (exterior_entropyClosed_mix_tendsto hA σ).sub (exterior_entropyClosed_mix_tendsto hB σ)
  apply le_of_tendsto_of_tendsto hL hC
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with u hu hu₁
  let r := exteriorFaithfulApprox A hA hAtr σ (show 0<u from hu) (show u≤1 from hu₁.le)
  let s := exteriorFaithfulApprox B hB hBtr σ (show 0<u from hu) (show u≤1 from hu₁.le)
  change exteriorEntropyClosed r.matrix σ-exteriorEntropyClosed s.matrix σ≤
    η+C*Real.sqrt (gaussianParentForm Q p (CFC.sqrt r.matrix))
  rw [exterior_entropyClosed_faithful,exterior_entropyClosed_faithful]
  exact h r s (exterior_same_marginal_mix A B σ.matrix hm u)

end TFIMCKG
